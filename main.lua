-- Music (v2.1): keyboard-first FLAC / MP3 / WAV player with M3U8 / M3U / M4U
-- playlists, ID3v1/v2 + FLAC Vorbis + WAV INFO metadata, auto-loaded from
-- sd:/music (and home:/music), shuffle, repeat, seek, filter, and sleep timer.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local floor, min, max, sin = math.floor, math.min, math.max, math.sin

local ROOTS = { "sd:/music", "home:/music" }
local s = ui.state{ files = {}, status = "", mode = "" }
local all_tracks = {}     -- { path, name, size, ext, title, artist, album, year, genre, is_pl }
local playlists  = {}     -- { path, name }
local active_pl  = nil    -- nil = All Tracks, else { name, tracks = {...} }
local files      = {}     -- currently visible entries (tracks or playlist items)
local stream, cur
local view, list_w
local pos, dur, state, ducked = 0, 0, nil, false
local title = "Nothing playing"
local artist_album = ""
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
  if active_pl then parts[#parts + 1] = "PL:" .. active_pl.name end
  if shuffle then parts[#parts + 1] = "Shuffle" end
  if rep_mode ~= "off" then parts[#parts + 1] = "Repeat:" .. rep_mode end
  if sleep_ends > 0 then
    local rem = max(0, (sleep_ends - timer.now()) // 60000 + 1)
    parts[#parts + 1] = "Sleep:" .. rem .. "m"
  end
  s.mode = #parts > 0 and table.concat(parts, " · ") or "Normal"
end

local function strip_ext(name)
  return (name:gsub("%.[^%.]+$", ""))
end

local function ext_of(name)
  return (name:lower():match("%.([^%.]+)$") or "")
end

local AUDIO_EXT = { flac = true, mp3 = true, wav = true }
local PL_EXT    = { m3u8 = true, m3u = true, m4u = true }

local function dir_of(path)
  return path:match("^(.*)/[^/]+$") or path
end

local function resolve_pl_entry(pl_dir, line)
  line = line:gsub("^%s+", ""):gsub("%s+$", ""):gsub("\\", "/")
  if line == "" or line:sub(1, 1) == "#" then return nil end
  if line:match("^[a-zA-Z]+:/") then return line end
  if line:sub(1, 4) == "/sd/" then return "sd:/" .. line:sub(5) end
  if line:sub(1, 1) == "/" then return "sd:/" .. line:sub(2) end
  return pl_dir .. "/" .. line
end

local function load_playlist(pl)
  local txt, err = fs.read(pl.path)
  if not txt then
    ui.toast("Can't read playlist: " .. tostring(err), 2000)
    return
  end
  -- Strip UTF-8 BOM if present
  if txt:sub(1, 3) == "\239\187\191" then txt = txt:sub(4) end
  local base = dir_of(pl.path)
  local tracks = {}
  local pending_title = nil
  for raw in (txt .. "\n"):gmatch("([^\r\n]*)\r?\n") do
    local line = raw:gsub("^%s+", ""):gsub("%s+$", "")
    if line:sub(1, 8):upper() == "#EXTINF:" then
      local lbl = line:match(",(.+)$")
      if lbl and lbl ~= "" then pending_title = lbl:gsub("^%s+", "") end
    elseif line ~= "" and line:sub(1, 1) ~= "#" then
      local full = resolve_pl_entry(base, line)
      if full then
        local name = full:match("([^/]+)$") or full
        local ext = ext_of(name)
        if AUDIO_EXT[ext] then
          local t = { path = full, name = name, size = 0, ext = ext, title = pending_title or strip_ext(name) }
          local st = fs.stat(full)
          if st then t.size = st.size or 0 end
          tracks[#tracks + 1] = t
        end
      end
      pending_title = nil
    end
  end
  active_pl = { name = strip_ext(pl.name), path = pl.path, tracks = tracks }
  update_mode_text()
  ui.toast(string.format("Playlist %s (%d tracks)", active_pl.name, #tracks), 1500)
end

local function apply_filter()
  files = {}
  local items = {}
  local q = filter_q:lower()
  local src = active_pl and active_pl.tracks or all_tracks
  if not active_pl and q == "" then
    for _, pl in ipairs(playlists) do
      files[#files + 1] = { is_pl = true, path = pl.path, name = pl.name }
      items[#items + 1] = "[PL] " .. strip_ext(pl.name) .. "\t" .. ext_of(pl.name):upper()
    end
  end
  for _, e in ipairs(src) do
    local hay = (e.name .. " " .. (e.title or "") .. " " .. (e.artist or "") .. " " .. (e.album or "")):lower()
    if q == "" or hay:find(q, 1, true) then
      files[#files + 1] = e
      local lbl = (e.artist and e.artist ~= "" and e.title and e.title ~= "")
                  and (e.artist .. " - " .. e.title)
                  or (e.title and e.title ~= "" and e.title or strip_ext(e.name))
      local rhs = e.size > 0 and string.format("%s %.1fM", e.ext:upper(), e.size / 1048576) or e.ext:upper()
      items[#items + 1] = lbl .. "\t" .. rhs
    end
  end
  if #items == 0 and #src > 0 then items[1] = "(no matching tracks)\t" end
  s.files = items
  if active_pl then
    s.status = string.format("%s: %d tracks (P for all)", active_pl.name, #files)
  elseif #all_tracks == 0 and #playlists == 0 then
    s.status = "No tracks yet: copy .flac/.mp3/.wav/.m3u8 into /music on the SD card"
  else
    s.status = q ~= "" and string.format("%d of %d tracks", #files, #all_tracks)
               or string.format("%d tracks%s", #all_tracks, #playlists > 0 and (" · " .. #playlists .. " pl") or "")
  end
end

local function scan_dir(dir, depth, seen)
  if depth > 4 then return end
  local ok, list = pcall(fs.list, dir)
  if not ok or not list then return end
  for _, e in ipairs(list) do
    local full = dir .. "/" .. e.name
    if e.dir then
      if e.name:sub(1, 1) ~= "." then scan_dir(full, depth + 1, seen) end
    else
      local ext = ext_of(e.name)
      if PL_EXT[ext] and not seen[full] then
        seen[full] = true
        playlists[#playlists + 1] = { path = full, name = e.name }
      elseif AUDIO_EXT[ext] and not seen[full] then
        seen[full] = true
        local t = { path = full, name = e.name, size = e.size or 0, ext = ext }
        if #all_tracks < 120 then
          local tok, tg = pcall(audio.tags, full)
          if tok and tg then
            t.title, t.artist, t.album, t.year, t.track, t.genre = tg.title, tg.artist, tg.album, tg.year, tg.track, tg.genre
          end
        end
        all_tracks[#all_tracks + 1] = t
      end
    end
  end
end

local function scan()
  all_tracks = {}
  playlists = {}
  active_pl = nil
  local seen = {}
  for _, root in ipairs(ROOTS) do
    if root == "home:/music" and not fs.exists(root) then pcall(fs.mkdir, root) end
    scan_dir(root, 0, seen)
  end
  table.sort(playlists, function(a, b) return a.name:lower() < b.name:lower() end)
  table.sort(all_tracks, function(a, b) return a.path:lower() < b.path:lower() end)
  update_mode_text()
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
  if artist_album ~= "" then
    local aa = #artist_album > 48 and (artist_album:sub(1, 46) .. "…") or artist_album
    c:text(tx, ty + 62, aa, "text", "small")
  end
  local sub = ducked and "Ducked while alert plays"
              or (stream and ((route == "headphones" and "Headphones" or "Speaker") ..
                              (track_meta ~= "" and (" · " .. track_meta) or "")) or s.mode)
  c:text(tx, ty + (artist_album ~= "" and 84 or 70), sub, "dim", "small")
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

local function first_track_idx()
  for i, e in ipairs(files) do if not e.is_pl then return i end end
  return nil
end

local function pick_next(delta)
  local first = first_track_idx()
  if not first then return nil end
  if rep_mode == "one" and delta == 0 and cur and files[cur] and not files[cur].is_pl then return cur end
  if shuffle then
    local pool = {}
    for i, e in ipairs(files) do if not e.is_pl and i ~= cur then pool[#pool + 1] = i end end
    if #pool > 0 then return pool[math.random(1, #pool)] end
    return cur
  end
  local step = (delta == 0) and 1 or delta
  local nxt = (cur or (first - 1)) + step
  while nxt >= 1 and nxt <= #files and files[nxt].is_pl do nxt = nxt + step end
  if nxt > #files then return rep_mode == "all" and first or nil end
  if nxt < 1 then
    if rep_mode == "all" then
      for i = #files, 1, -1 do if not files[i].is_pl then return i end end
    end
    return nil
  end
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
  local entry = files[i]
  if not entry then return end
  if entry.is_pl then
    load_playlist(entry)
    apply_filter()
    local f1 = first_track_idx()
    if f1 then play(f1) end
    return
  end
  if stream then stream:close() end
  local full = entry.path
  local st, err = audio.play(full, { category = "media", on_event = on_event })
  if not st then
    stream, cur, track_meta, artist_album = nil, nil, "", ""
    title = entry.name
    s.status = "Can't play: " .. err
    view:redraw()
    return
  end
  stream, cur = st, i
  -- Lazy-load tags if not already fetched during scan (e.g. from playlist or >120 tracks)
  if not entry.title and not entry.artist then
    local tok, tg = pcall(audio.tags, full)
    if tok and tg then
      entry.title, entry.artist, entry.album, entry.year, entry.track, entry.genre =
        tg.title, tg.artist, tg.album, tg.year, tg.track, tg.genre
    end
  end
  local fmt = (entry.ext or ext_of(entry.name)):upper()
  title = (entry.title and entry.title ~= "") and entry.title or strip_ext(entry.name)
  local aa = {}
  if entry.artist and entry.artist ~= "" then aa[#aa + 1] = entry.artist end
  if entry.album and entry.album ~= "" then aa[#aa + 1] = entry.album end
  if entry.year and entry.year ~= "" then aa[#aa + 1] = entry.year end
  artist_album = table.concat(aa, " · ")
  local info = audio.info(full)
  local meta_parts = { fmt }
  if info then meta_parts[#meta_parts + 1] = string.format("%.1f kHz %s", info.rate / 1000, info.channels == 2 and "stereo" or "mono") end
  if entry.genre and entry.genre ~= "" then meta_parts[#meta_parts + 1] = entry.genre end
  track_meta = table.concat(meta_parts, " · ")
  s.status = ""
  if list_w then list_w:select(i) end
  kv.set("last", full)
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
win:command{ id = "playlists", title = "Cycle playlists / All tracks", keys = "p", fn = function()
  if #playlists == 0 then ui.toast("No .m3u8 / .m3u playlists found", 1500); return end
  if not active_pl then
    load_playlist(playlists[1])
  else
    local idx = 0
    for i, pl in ipairs(playlists) do if pl.path == active_pl.path then idx = i; break end end
    if idx > 0 and idx < #playlists then load_playlist(playlists[idx + 1])
    else active_pl = nil; update_mode_text(); ui.toast("All tracks", 1200) end
  end
  apply_filter()
end }
win:command{ id = "rescan", title = "Rescan sd:/music", keys = "Ctrl+R", fn = scan }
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
  if f.path == last and list_w then list_w:select(i) end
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
