-- Music: a keyboard-first player for the WAV files in home:/music.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local DIR = "home:/music"
local s = ui.state{ files = {}, title = "Nothing playing", where = "", bar = "", info = "", status = "" }
local files = {}
local stream, cur

local function mmss(ms)
  ms = math.floor((ms or 0) / 1000)
  return string.format("%d:%02d", ms // 60, ms % 60)
end

local function scan()
  local list, err = fs.list(DIR)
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

local list_w

local function stop()
  if stream then stream:close() end
  stream, cur = nil, nil
  s.title, s.where, s.bar = "Nothing playing", "", ""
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
  elseif what == "ducked" then
    s.status = "Quieter while an alert plays"
  elseif what == "unducked" then
    s.status = ""
  end
end

play = function(i)
  if not files[i] then return end
  if stream then stream:close() end
  local st, err = audio.play(DIR .. "/" .. files[i], { category = "media", on_event = on_event })
  if not st then
    stream, cur = nil, nil
    s.title = files[i]
    s.status = "Can't play: " .. err
    return
  end
  stream, cur = st, i
  s.title = (files[i]:gsub("%.[wW][aA][vV]$", ""))
  s.status = ""
  if list_w then list_w:select(i) end
  kv.set("last", files[i])
end

local function toggle()
  if stream then
    local state = stream:state()
    if state == "playing" then stream:pause()
    elseif state == "paused" then stream:resume()
    else play(cur or 1) end
  else
    play((list_w and list_w:selected()) or 1)
  end
end

local function seek(d)
  if not stream then return end
  local pos = stream:position() + d
  stream:seek(pos < 0 and 0 or pos)
end

local function volume(d)
  local v = audio.volume(audio.volume() + d)
  s.info = string.format("Volume %d%%  ·  %s", v, audio.route())
end

local function update()
  local route = audio.route()
  s.info = string.format("Volume %d%%  ·  %s", audio.volume(), route == "headphones" and "Headphones" or "Speaker")
  if not stream then return end
  local state, ducked = stream:state()
  local pos, dur = stream:position(), stream:duration() or 0
  local n = 30
  local k = dur > 0 and math.floor(n * pos / dur + 0.5) or 0
  if k > n then k = n end
  s.bar = string.rep("=", k) .. string.rep("-", n - k)
  s.where = string.format("%s  %s / %s%s", state == "paused" and "Paused" or "Playing", mmss(pos), mmss(dur),
                          ducked and "  (ducked)" or "")
end

local win = ui.window{
  title = "Music",
  ui.split{ ratio = 0.5,
    ui.list{ items = s.bind.files, id = "list", focus = true,
             on_activate = function(w, i) play(i) end },
    ui.column{
      ui.text{ "Now playing", style = "dim" },
      ui.text{ s.bind.title, style = "title", wrap = true },
      ui.text{ s.bind.where },
      ui.text{ s.bind.bar, style = "mono" },
      ui.row{
        ui.button{ "Play/Pause", key = "Space", hint = "Space", on_press = toggle },
        ui.button{ "Stop", key = "s", on_press = stop },
      },
      ui.row{
        ui.button{ "Vol -", key = "Ctrl+Down", hint = "^Dn", on_press = function() volume(-10) end },
        ui.button{ "Vol +", key = "Ctrl+Up", hint = "^Up", on_press = function() volume(10) end },
      },
      ui.text{ s.bind.info, style = "small" },
      ui.text{ s.bind.status, style = "small", wrap = true },
    },
  },
}
list_w = win:find("list")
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
update()
timer.every(500, update)
