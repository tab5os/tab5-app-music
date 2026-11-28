-- Music: a keyboard-first player for the WAV files in home:/music. The right
-- pane draws the track: cover art made from its name, a progress bar that
-- moves smoothly while it plays (tap it to seek), and the volume.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local floor, min, max, sin, cos = math.floor, math.min, math.max, math.sin, math.cos

local DIR = "home:/music"
local s = ui.state{ files = {}, status = "" }
local files = {}
local stream, cur
local view
local pos, dur, state, ducked = 0, 0, nil, false
local title = "Nothing playing"
local vol, route = audio.volume(), audio.route()
local bar_box                                -- x, y, w, h of the progress bar (for taps)
local beat = 0                               -- the playing indicator's phase
local covers = {}                            -- title -> recorded cover

local function mmss(ms)
  ms = floor((ms or 0) / 1000)
  return string.format("%d:%02d", ms // 60, ms % 60)
end

local function scan()
  local list = fs.list(DIR)
  if not list then
    fs.mkdir(DIR)
    list = {}
  end
  files = {}
  local items = {}
  for _, e in ipairs(list) do
    if not e.dir and e.name:lower():match("%.wav$") then
      files[#files + 1] = e.name
      items[#items + 1] = string.format("%s\t%.1f MB", (e.name:gsub("%.[wW][aA][vV]$", "")), e.size / 1048576)
    end
  end
  s.files = items
  s.status = #files == 0 and "No .wav files yet: copy some into /home/music on the SD card" or
             (#files .. " tracks")
end

-- ---- drawing -----------------------------------------------------------------------------

local HUES = { "#ff6b8b", "#ffb547", "#7ee081", "#4cc2ff", "#b68cff", "#5ce1e6", "#ff9f5a", "#ffd166" }

local function hash(str)
  local h = 5381
  for i = 1, #str do h = (h * 33 + str:byte(i)) % 2147483647 end
  return h
end

-- A cover from the name: a field in one hue, a disc and a ring in another,
-- placed by a hash of the name (shapes stay inside the square).
local function cover(c, name, size)
  local key = name .. "@" .. size
  if covers[key] then return covers[key] end
  local h = hash(name)
  local a, b = HUES[h % #HUES + 1], HUES[(h // 8) % #HUES + 1]
  if a == b then b = HUES[(h % #HUES + 3) % #HUES + 1] end
  local function f(shift, lo, hi) return lo + (hi - lo) * ((h >> shift) & 15) / 15 end
  local rec = c:record(function(c)
    c:fill_rect(0, 0, size, size, "surface2", 18)
    c:alpha(0.55):fill_rect(0, 0, size, size, a, 18)
    local dx, dy = f(4, 0.36, 0.64) * size, f(8, 0.36, 0.64) * size
    local dr = min(dx, dy, size - dx, size - dy) - 10
    c:alpha(0.85):fill_circle(dx, dy, dr, b)
    local rx, ry = f(12, 0.25, 0.75) * size, f(16, 0.25, 0.75) * size
    local rr = min(rx, ry, size - rx, size - ry) * 0.7
    c:alpha(0.7):circle(rx, ry, rr, "#ffffff", max(4, size // 40))
    for i = 0, 2 do
      local y = size * (0.78 + i * 0.06)
      c:alpha(0.35):line(size * 0.1, y, size * (0.9 - i * 0.18), y, "#ffffff", 3)
    end
    c:alpha(1)
  end)
  covers[key] = rec
  return rec
end

local function draw(c, w, h)
  c:clear("bg")
  local wide = w >= 560
  local size = floor(min(wide and w * 0.42 or w - 32, h * (wide and 0.62 or 0.42), 340))
  local ax, ay = 16, 16
  local name = cur and title or nil
  if name then
    c:sprite(cover(c, name, size), ax, ay)
  else
    c:fill_rect(ax, ay, size, size, "surface", 18)
    c:text(ax + size / 2, ay + size / 2, "No track", "dim", "body", "cm")
  end
  -- title block: right of the cover (wide) or under it
  local tx, ty, tw
  if wide then tx, ty, tw = ax + size + 28, ay + 8, w - (ax + size + 28) - 16
  else tx, ty, tw = 16, ay + size + 16, w - 32 end
  c:text(tx, ty, state == "paused" and "Paused" or state and "Now playing" or "Ready", "dim", "small")
  -- the playing indicator: four bars, only while playing
  if state == "playing" then
    for i = 1, 4 do
      local v = 0.35 + 0.65 * math.abs(sin(beat * (1.7 + i * 0.6) + i * 1.3))
      local bh = 18 * v
      c:fill_rect(tx + tw - 4 - (5 - i) * 9, ty + 20 - bh, 6, bh, "accent", 2)
    end
  end
  local shown = title
  if #shown > 40 then shown = shown:sub(1, 38) .. "…" end
  c:text(tx, ty + 28, shown, name and "text" or "dim", "title")
  c:text(tx, ty + 70, ducked and "Quieter while an alert plays" or (stream and route == "headphones" and
         "Headphones" or stream and "Speaker" or ""), "dim", "small")
  -- progress
  local by = wide and ay + size - 60 or ty + 100
  local frac = dur > 0 and min(1, pos / dur) or 0
  bar_box = { tx, by - 14, tw, 36 }
  c:fill_rect(tx, by, tw, 8, "surface2", 4)
  if frac > 0 then c:fill_rect(tx, by, max(8, tw * frac), 8, "accent", 4) end
  if stream then
    c:fill_circle(tx + tw * frac, by + 4, 11, "text")
  end
  c:text(tx, by + 22, stream and mmss(pos) or "0:00", "dim", "small")
  c:text(tx + tw, by + 22, stream and dur > 0 and ("-" .. mmss(dur - pos)) or "", "dim", "small", "rt")
  -- volume
  local vy = wide and ay + size + 24 or by + 56
  if vy + 30 < h then
    c:text(tx, vy, "Volume", "dim", "small", "lm")
    local vx, vw = tx + 90, max(40, min(tw - 150, 260))
    c:fill_rect(vx, vy - 4, vw, 8, "surface2", 4)
    c:fill_rect(vx, vy - 4, max(8, vw * vol / 100), 8, "text", 4)
    c:text(vx + vw + 14, vy, vol .. "%", "dim", "small", "lm")
  end
end

-- ---- playback ----------------------------------------------------------------------------

local list_w

local function poll()
  vol, route = audio.volume(), audio.route()
  if stream then
    state, ducked = stream:state()
    pos, dur = stream:position(), stream:duration() or 0
  else
    state, ducked, pos, dur = nil, false, 0, 0
  end
end

local function animate()
  if view:animating() then return end
  -- While playing: the bar and the indicator move every frame (60 Hz on
  -- screen; nothing off screen). Stops by itself when playback stops.
  view:animate(function(c, dt)
    if not stream then return false end
    poll()
    if state ~= "playing" then return false end
    beat = beat + dt * 3
  end)
end

local function stop()
  if stream then stream:close() end
  stream, cur = nil, nil
  title = "Nothing playing"
  poll()
  view:redraw()
end

local play

local function on_event(what)
  if what == "ended" then
    if cur and cur < #files then play(cur + 1) else stop() end
  elseif what == "error" then
    s.status = "Read error"
    stop()
  elseif what == "paused" then
    s.status = "Paused: another app is playing media (Space resumes)"
  elseif what == "unducked" then
    s.status = ""
  end
  poll()
  view:redraw()
  if state == "playing" then animate() end
end

play = function(i)
  if not files[i] then return end
  if stream then stream:close() end
  local st, err = audio.play(DIR .. "/" .. files[i], { category = "media", on_event = on_event })
  if not st then
    stream, cur = nil, nil
    title = files[i]
    s.status = "Can't play: " .. err
    view:redraw()
    return
  end
  stream, cur = st, i
  title = (files[i]:gsub("%.[wW][aA][vV]$", ""))
  s.status = ""
  if list_w then list_w:select(i) end
  kv.set("last", files[i])
  poll()
  view:redraw()
  animate()
end

local function toggle()
  if stream then
    local st = stream:state()
    if st == "playing" then stream:pause()
    elseif st == "paused" then stream:resume()
    else play(cur or 1) end
  else
    play((list_w and list_w:selected()) or 1)
  end
  poll()
  view:redraw()
  if state == "playing" then animate() end
end

local function seek_to(ms)
  if not stream then return end
  stream:seek(max(0, ms))
  poll()
  view:redraw()
end

local function seek(d) if stream then seek_to(stream:position() + d) end end

local function volume(d)
  audio.volume(audio.volume() + d)
  poll()
  view:redraw()
end

local win = ui.window{
  title = "Music",
  ui.split{ ratio = 0.42,
    ui.list{ items = s.bind.files, id = "list", focus = true,
             on_activate = function(w, i) play(i) end },
    ui.column{ grow = 1,
      ui.canvas{ id = "view", grow = 1, on_draw = draw, on_press = function(c, x, y)
        local b = bar_box
        if b and stream and dur > 0 and x >= b[1] - 10 and x <= b[1] + b[3] + 10 and y >= b[2] and y <= b[2] + b[4] then
          seek_to(dur * max(0, min(1, (x - b[1]) / b[3])))
        end
      end },
      ui.row{
        ui.button{ "Play/Pause", key = "Space", hint = "Space", on_press = toggle },
        ui.button{ "Stop", key = "s", on_press = stop },
        ui.button{ "Vol -", key = "Ctrl+Down", hint = "^Dn", on_press = function() volume(-10) end },
        ui.button{ "Vol +", key = "Ctrl+Up", hint = "^Up", on_press = function() volume(10) end },
      },
      ui.text{ s.bind.status, style = "small", wrap = true },
    },
  },
}
list_w = win:find("list")
view = win:find("view")
win:on_key("Left", function() seek(-10000) end)
win:on_key("Right", function() seek(10000) end)
win:command{ id = "rescan", title = "Rescan home:/music", keys = "Ctrl+R", fn = scan }

function on_command(id)
  if id == "rescan" then scan()
  elseif id == "toggle" then toggle() end
end

function on_suspend() end

scan()
local last = kv.get("last")
for i, f in ipairs(files) do
  if f == last and list_w then list_w:select(i) end
end
poll()
-- Volume and route can change from elsewhere (keys, headphones): a slow poll.
timer.every(1000, function()
  local v, r = audio.volume(), audio.route()
  if v ~= vol or r ~= route or (stream and state ~= "playing") then poll(); view:redraw() end
end)
