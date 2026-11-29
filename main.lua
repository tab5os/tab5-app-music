-- Music (v2): keyboard-first WAV player for home:/music with shuffle, repeat
-- (off/all/one), prev/next, mute, clickable seek & volume bars, WAV metadata,
-- live track filter, and sleep timer.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local floor, min, max, sin = math.floor, math.min, math.max, math.sin

local DIR = "home:/music"
local s = ui.state{ files = {}, status = "", mode = "" }
local all_files, files = {}, {}
local stream, cur
local view, list_w
local pos, dur, state, ducked = 0, 0, nil, false
local title = "Nothing playing"
local track_meta = ""
local vol, route = audio.volume(), audio.route()
local mute_saved = 70
local bar_box, vol_box
local beat = 0
local covers = {}
local filter_q = ""

local shuffle = kv.get("shuffle", false)
local rep_modes = { "off", "all", "one" }
local rep_mode = kv.get("repeat", "off")
local sleep_min = 0
local sleep_ends = 0

local function mmss(ms)
  ms = floor((ms or 0) / 1000)
  return string.format("%d:%02d", ms // 60, ms % 60)
end

local function update_mode_text()
  local parts = {}
  if shuffle then parts[#parts + 1] = "Shuffle" end
  if rep_mode ~= "off" then parts[#parts + 1] = "Repeat:" .. rep_mode end
  if sleep_ends > 0 then
    local rem = max(0, (sleep_ends - timer.now()) // 60000 + 1)
    parts[#parts + 1] = "Sleep:" .. rem .. "m"
  end
  s.mode = #parts > 0 and table.concat(parts, " · ") or "Normal"
end

local function apply_filter()
  files = {}
  local items = {}
  local q = filter_q:lower()
  for _, e in ipairs(all_files) do
    if q == "" or e.name:lower():find(q, 1, true) then
      files[#files + 1] = e.name
      items[#items + 1] = string.format("%s\t%.1f MB", (e.name:gsub("%.([wW][aA][vV]|[mM][pP]3)$", ""):gsub("%.[wW][aA][vV]$", ""):gsub("%.[mM][pP]3$", "")), e.size / 1048576)
    end
  end
  if #items == 0 and #all_files > 0 then items[1] = "(no matching tracks)\t" end
  s.files = items
  s.status = #all_files == 0 and "No .wav or .mp3 files yet: copy some into /home/music on the SD card"
             or (q ~= "" and string.format("%d of %d tracks", #files, #all_files) or (#files .. " tracks"))
end

local function scan()
  local list = fs.list(DIR)
  if not list then
    fs.mkdir(DIR)
    list = {}
  end
  all_files = {}
  for _, e in ipairs(list) do
    local nl = e.name:lower()
    if not e.dir and (nl:match("%.wav$") or nl:match("%.mp3$")) then
      all_files[#all_files + 1] = e
    end
  end
  table.sort(all_files, function(a, b) return a.name:lower() < b.name:lower() end)
  apply_filter()
end

-- ---- drawing -----------------------------------------------------------------------------

local HUES = { "#ff6b8b", "#ffb547", "#7ee081", "#4cc2ff", "#b68cff", "#5ce1e6", "#ff9f5a", "#ffd166" }

local function hash(str)
  local h = 5381
  for i = 1, #str do h = (h * 33 + str:byte(i)) % 2147483647 end
  return h
end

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
  local size = floor(min(wide and w * 0.40 or w - 32, h * (wide and 0.60 or 0.40), 320))
  local ax, ay = 16, 16
  local name = cur and title or nil
  if name then
    c:sprite(cover(c, name, size), ax, ay)
  else
    c:fill_rect(ax, ay, size, size, "surface", 18)
    c:text(ax + size / 2, ay + size / 2, "No track", "dim", "body", "cm")
  end
  local tx, ty, tw
  if wide then tx, ty, tw = ax + size + 28, ay + 8, w - (ax + size + 28) - 16
  else tx, ty, tw = 16, ay + size + 16, w - 32 end
  c:text(tx, ty, state == "paused" and "Paused" or state and "Now playing" or "Ready", "dim", "small")
  if state == "playing" then
    for i = 1, 4 do
      local v = 0.35 + 0.65 * math.abs(sin(beat * (1.7 + i * 0.6) + i * 1.3))
      local bh = 18 * v
      c:fill_rect(tx + tw - 4 - (5 - i) * 9, ty + 20 - bh, 6, bh, "accent", 2)
    end
  end
  local shown = title
  if #shown > 38 then shown = shown:sub(1, 36) .. "…" end
  c:text(tx, ty + 28, shown, name and "text" or "dim", "title")
  local sub = ducked and "Ducked while alert plays"
              or (stream and ((route == "headphones" and "Headphones" or "Speaker") ..
                              (track_meta ~= "" and (" · " .. track_meta) or "")) or s.mode)
  c:text(tx, ty + 70, sub, "dim", "small")
  -- progress
  local by = wide and ay + size - 60 or ty + 100
  local frac = dur > 0 and min(1, pos / dur) or 0
  bar_box = { tx, by - 14, tw, 36 }
  c:fill_rect(tx, by, tw, 8, "surface2", 4)
  if frac > 0 then c:fill_rect(tx, by, max(8, tw * frac), 8, "accent", 4) end
  if stream then c:fill_circle(tx + tw * frac, by + 4, 11, "text") end
  c:text(tx, by + 22, stream and mmss(pos) or "0:00", "dim", "small")
  c:text(tx + tw, by + 22, stream and dur > 0 and ("-" .. mmss(dur - pos)) or "", "dim", "small", "rt")
  -- volume (clickable)
  local vy = wide and ay + size + 24 or by + 56
  if vy + 30 < h then
    c:text(tx, vy, vol == 0 and "Muted" or "Volume", "dim", "small", "lm")
    local vx, vw = tx + 90, max(40, min(tw - 150, 260))
    vol_box = { vx, vy - 14, vw, 28 }
    c:fill_rect(vx, vy - 4, vw, 8, "surface2", 4)
    if vol > 0 then c:fill_rect(vx, vy - 4, max(8, vw * vol / 100), 8, "text", 4) end
    c:text(vx + vw + 14, vy, vol .. "%", "dim", "small", "lm")
  end
end

-- ---- playback ----------------------------------------------------------------------------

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
  view:animate(function(c, dt)
    if not stream then return false end
    poll()
    if state ~= "playing" then return false end
    beat = beat + dt * 3
  end)
end

local function stop()
  if stream then stream:close() end
  stream, cur, track_meta = nil, nil, ""
  title = "Nothing playing"
  poll()
  view:redraw()
end

local play

local function pick_next(delta)
  if #files == 0 then return nil end
  if rep_mode == "one" and delta == 0 then return cur end
  if shuffle and #files > 1 then
    local n = math.random(1, #files)
    if n == cur then n = (n % #files) + 1 end
    return n
  end
  local nxt = (cur or 0) + (delta == 0 and 1 or delta)
  if nxt > #files then return rep_mode == "all" and 1 or nil end
  if nxt < 1 then return rep_mode == "all" and #files or 1 end
  return nxt
end

local function on_event(what)
  if what == "ended" then
    local nxt = pick_next(0)
    if nxt then play(nxt) else stop() end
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
  local full = DIR .. "/" .. files[i]
  local st, err = audio.play(full, { category = "media", on_event = on_event })
  if not st then
    stream, cur, track_meta = nil, nil, ""
    title = files[i]
    s.status = "Can't play: " .. err
    view:redraw()
    return
  end
  stream, cur = st, i
  local is_mp3 = files[i]:lower():match("%.mp3$") ~= nil
  title = (files[i]:gsub("%.[wW][aA][vV]$", ""):gsub("%.[mM][pP]3$", ""))
  local info = audio.info(full)
  track_meta = info and string.format("%s · %.1f kHz %s", is_mp3 and "MP3" or "WAV", info.rate / 1000, info.channels == 2 and "stereo" or "mono") or ""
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
  audio.volume(max(0, min(100, audio.volume() + d)))
  poll()
  view:redraw()
end

local function toggle_mute()
  local cur_v = audio.volume()
  if cur_v > 0 then mute_saved = cur_v; audio.volume(0)
  else audio.volume(mute_saved > 0 and mute_saved or 70) end
  poll()
  view:redraw()
end

local function toggle_shuffle()
  shuffle = not shuffle
  kv.set("shuffle", shuffle)
  update_mode_text()
  ui.toast(shuffle and "Shuffle on" or "Shuffle off", 1200)
end

local function cycle_repeat()
  for i, m in ipairs(rep_modes) do
    if m == rep_mode then rep_mode = rep_modes[i % #rep_modes + 1]; break end
  end
  kv.set("repeat", rep_mode)
  update_mode_text()
  ui.toast("Repeat: " .. rep_mode, 1200)
end

local function cycle_sleep()
  local opts = { 0, 15, 30, 60 }
  for i, m in ipairs(opts) do
    if m == sleep_min then sleep_min = opts[i % #opts + 1]; break end
  end
  sleep_ends = sleep_min > 0 and (timer.now() + sleep_min * 60000) or 0
  update_mode_text()
  ui.toast(sleep_min > 0 and ("Sleep timer: " .. sleep_min .. " min") or "Sleep timer off", 1400)
end

local win = ui.window{
  title = "Music",
  ui.split{ ratio = 0.40,
    ui.column{ grow = 1,
      ui.field{ id = "search", placeholder = "Filter tracks (Ctrl+F)", on_change = function(_, t)
        filter_q = t or ""
        apply_filter()
      end, on_submit = function() list_w:focus() end },
      ui.list{ items = s.bind.files, id = "list", focus = true,
               on_activate = function(w, i) play(i) end },
    },
    ui.column{ grow = 1,
      ui.canvas{ id = "view", grow = 1, on_draw = draw, on_press = function(c, x, y)
        local b = bar_box
        if b and stream and dur > 0 and x >= b[1] - 10 and x <= b[1] + b[3] + 10 and y >= b[2] and y <= b[2] + b[4] then
          seek_to(dur * max(0, min(1, (x - b[1]) / b[3])))
          return
        end
        local vb = vol_box
        if vb and x >= vb[1] - 10 and x <= vb[1] + vb[3] + 10 and y >= vb[2] and y <= vb[2] + vb[4] then
          audio.volume(floor(100 * max(0, min(1, (x - vb[1]) / vb[3])) + 0.5))
          poll()
          view:redraw()
        end
      end },
      ui.row{
        ui.button{ "Prev", key = "[", on_press = function() local i = pick_next(-1); if i then play(i) end end },
        ui.button{ "Play/Pause", key = "Space", hint = "Space", on_press = toggle },
        ui.button{ "Next", key = "]", on_press = function() local i = pick_next(1); if i then play(i) end end },
        ui.button{ "Stop", key = "s", on_press = stop },
      },
      ui.row{
        ui.button{ "Shuffle", key = "h", on_press = toggle_shuffle },
        ui.button{ "Repeat", key = "l", on_press = cycle_repeat },
        ui.button{ "Mute", key = "m", on_press = toggle_mute },
        ui.button{ "Sleep", key = "t", on_press = cycle_sleep },
      },
      ui.row{
        ui.text{ s.bind.mode, style = "small", grow = 1 },
        ui.text{ s.bind.status, style = "small" },
      },
    },
  },
}
list_w = win:find("list")
view = win:find("view")

win:command{ id = "find", title = "Filter tracks", keys = "Ctrl+F", fn = function() win:find("search"):focus() end }
win:command{ id = "rescan", title = "Rescan home:/music", keys = "Ctrl+R", fn = scan }
win:command{ id = "vol_down", title = "Volume down", keys = "Ctrl+Down", fn = function() volume(-10) end }
win:command{ id = "vol_up", title = "Volume up", keys = "Ctrl+Up", fn = function() volume(10) end }
win:command{ id = "seek_back", title = "Seek back 10 s", keys = "Left", hidden = true, fn = function() seek(-10000) end }
win:command{ id = "seek_fwd", title = "Seek forward 10 s", keys = "Right", hidden = true, fn = function() seek(10000) end }

function on_command(id)
  if id == "rescan" then scan()
  elseif id == "toggle" then toggle() end
end

function on_suspend() end

update_mode_text()
scan()
local last = kv.get("last")
for i, f in ipairs(files) do
  if f == last and list_w then list_w:select(i) end
end
poll()
timer.every(1000, function()
  if sleep_ends > 0 and timer.now() >= sleep_ends then
    sleep_ends, sleep_min = 0, 0
    stop()
    update_mode_text()
    ui.toast("Sleep timer: playback stopped", 2000)
  elseif sleep_ends > 0 then
    update_mode_text()
  end
  local v, r = audio.volume(), audio.route()
  if v ~= vol or r ~= route or (stream and state ~= "playing") then poll(); view:redraw() end
end)
