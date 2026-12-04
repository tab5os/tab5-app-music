-- Music: FLAC / MP3 / WAV library player.
-- Flush left sidebar (Songs / Albums / Artists / Playlists / Queue) + the
-- library stage + a docked player bar (now playing · transport + seek · volume).
--
-- Keys: Ctrl+1..5 sections, Enter plays / opens, Esc back, Space play/pause,
-- Ctrl+Left / Ctrl+Right previous / next, A add the selected song to a
-- playlist, Ctrl+S save the queue as a playlist, N new playlist, Del remove.
-- Playlists are plain .m3u files in sd:/music/Playlists (other players read
-- them too); .m3u files anywhere in the library show up as playlists.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local floor, max = math.floor, math.max

local ROOTS = { "sd:/music", "home:/music" }
local PL_DIR = "sd:/music/Playlists"
local AUDIO_EXT = { flac = true, mp3 = true, wav = true }
local LIST_EXT  = { m3u = true, m3u8 = true }
local IMG_EXT   = { jpg = true, jpeg = true, png = true, bmp = true }
local ART_NAMES = { cover = 1, folder = 2, front = 3, album = 4 }

local function mmss(ms)
  ms = floor(max(0, ms or 0) / 1000)
  return string.format("%d:%02d", ms // 60, ms % 60)
end
local function nz(v) if v and v ~= "" then return v end end
local function strip_ext(name) return (name:gsub("%.[^%.]+$", "")) end
local function ext_of(name) return (name:lower():match("%.([^%.]+)$") or "") end
local function dir_of(path) return path:match("^(.*)/[^/]+$") or path end
local function base_of(path) return path:match("([^/]+)$") or path end
local function sort_key(s) return (s or ""):lower():gsub("^the%s+", "") end
local function plural(n, w) return n .. " " .. w .. (n == 1 and "" or "s") end
-- "01 - Harbor.flac", "01. Harbor", "1 Harbor" -> "Harbor"
local function clean_title(name)
  local t = strip_ext(name)
  local rest = t:match("^%d%d?%d?%s*[%.%-_]?%s+(.+)$")
  return rest or t
end

-- ---- library & playback state ----
local tracks, by_path, albums, artists, songs, dir_art, playlists = {}, {}, {}, {}, {}, {}, {}
local queue, qpos, stream, cur_t = {}, 0, nil, nil
local state, pos_ms, dur_ms, vol = "stopped", 0, 0, audio.volume()
local shuffle = kv.get("shuffle", false)
local rep_mode = kv.get("repeat", "off")
local pic_cache = {}
local win, split_w, nav_list, album_grid, item_list, play_btn, shuf_btn, rep_btn, seek_sl, vol_sl, back_btn, playall_btn
local name_row, name_field, filter_field
local SONGS, ALBUMS, ARTISTS, PLAYLISTS, QUEUE = 1, 2, 3, 4, 5
local SECTION_NAMES = { "Songs", "Albums", "Artists", "Playlists", "Queue" }
local section = SONGS
local drill_album, drill_artist, drill_list = nil, nil, nil
local query = ""
local filtered = {}
local naming                 -- fn(name) while the name row is open

local I = ui.icon
local NAV_ICONS = { I.music, I.disc, I.user, I.list, I.bars }
local s = ui.state{
  nav        = {},
  heading    = "Songs",
  meta       = "",
  now_title  = "Not playing",
  now_artist = "",
  elapsed    = "0:00",
  total      = "0:00",
}

local function get_pic(path, sz)
  if not path then return nil end
  local key = path .. "@" .. sz
  if pic_cache[key] ~= nil then return pic_cache[key] or nil end
  local p = ui.picture(path, { width = sz, height = sz, crop = true })
  pic_cache[key] = p or false
  return p
end

local function update_nav()
  local counts = { #songs, #albums, #artists, #playlists, #queue }
  local items = {}
  for i, n in ipairs(SECTION_NAMES) do items[i] = NAV_ICONS[i] .. "  " .. n .. "\t" .. counts[i] end
  s.nav = items
end

local function update_player_bar()
  if cur_t then
    s.now_title  = nz(cur_t.title) or clean_title(cur_t.name)
    s.now_artist = (nz(cur_t.artist) or "Unknown artist") .. (nz(cur_t.album) and ("  ·  " .. cur_t.album) or "")
  else
    s.now_title  = "Not playing"
    s.now_artist = #tracks > 0 and plural(#tracks, "song") or "Add music to sd:/music"
  end
  s.elapsed = mmss(pos_ms)
  s.total   = mmss(dur_ms)
  if play_btn then play_btn:set_text(state == "playing" and I.pause or I.play) end
  if shuf_btn then shuf_btn:set_text(shuffle and (I.shuffle .. " •") or I.shuffle) end
  if rep_btn then
    rep_btn:set_text(rep_mode == "one" and (I.loop .. " 1") or rep_mode == "all" and (I.loop .. " •") or I.loop)
  end
  if seek_sl then
    seek_sl:set_range(0, max(1, dur_ms))
    seek_sl:set_value(pos_ms)
  end
  if vol_sl then vol_sl:set_value(vol) end
end

local play_at -- forward
local refresh_view -- forward

local function next_track()
  if #queue == 0 then return end
  if rep_mode == "one" then play_at(qpos); return end
  if qpos < #queue then play_at(qpos + 1)
  elseif rep_mode == "all" then play_at(1)
  else state = "stopped"; update_player_bar() end
end

local function prev_track()
  if stream and pos_ms > 3000 then stream:seek(0); pos_ms = 0; update_player_bar(); return end
  if qpos > 1 then play_at(qpos - 1) elseif #queue > 0 then play_at(#queue) end
end

play_at = function(idx)
  local t = queue[idx]
  if not t then return end
  if stream then stream:close(); stream = nil end
  qpos, cur_t, pos_ms = idx, t, 0
  local p, err
  p, err = audio.play(t.path, { category = "media", on_event = function(what)
    if p ~= stream then return end
    if what == "ended" then next_track()
    elseif what == "stopped" or what == "error" then state = "stopped"; update_player_bar() end
  end })
  if not p then ui.toast("Can't play: " .. tostring(err), 2000); state = "stopped"; update_player_bar(); return end
  stream = p
  dur_ms = p:duration() or t.dur_ms or 0
  state = "playing"
  update_nav()
  update_player_bar()
  refresh_view()
end

local function play_list(list, start_idx)
  if #list == 0 then return end
  queue = {}
  for i, t in ipairs(list) do queue[i] = t end
  if shuffle and #queue > 1 then
    local pick = queue[start_idx or 1]
    table.remove(queue, start_idx or 1)
    for i = #queue, 2, -1 do
      local j = math.random(i)
      queue[i], queue[j] = queue[j], queue[i]
    end
    table.insert(queue, 1, pick)
    start_idx = 1
  end
  play_at(start_idx or 1)
end

local function toggle_play()
  if not stream then
    if #queue > 0 then play_at(qpos > 0 and qpos or 1)
    elseif #songs > 0 then play_list(songs, 1) end
    return
  end
  if state == "playing" then stream:pause(); state = "paused"
  else stream:resume(); state = "playing" end
  update_player_bar()
end

-- ---- playlists (.m3u) ----

local function norm_path(p)
  local scheme, rest = p:match("^(%a+:/)(.*)$")
  if not scheme then return p end
  local out = {}
  for part in rest:gmatch("[^/]+") do
    if part == ".." then out[#out] = nil elseif part ~= "." then out[#out + 1] = part end
  end
  return scheme .. table.concat(out, "/")
end

local function track_for(path)
  local t = by_path[path:lower()]
  if t then return t end
  t = { path = path, name = base_of(path), dir = dir_of(path), ext = ext_of(path), missing = not fs.exists(path) }
  return t
end

local function load_playlist(pl)
  local text = fs.read(pl.path) or ""
  local base = dir_of(pl.path)
  local list = {}
  for line in text:gmatch("[^\r\n]+") do
    line = line:gsub("^%s+", ""):gsub("%s+$", "")
    if line ~= "" and line:sub(1, 1) ~= "#" then
      local p = line:gsub("\\", "/")
      if p:match("^/sd/") then p = "sd:/" .. p:sub(5)            -- device paths
      elseif not p:match("^%a+:/") then p = base .. "/" .. p end   -- relative to the playlist
      list[#list + 1] = track_for(norm_path(p))
    end
  end
  pl.tracks = list
  return list
end

-- Paths are written relative to the playlist (other players understand them).
local function rel_to_pl_dir(path)
  local root = "sd:/music/"
  if path:sub(1, #root) == root then return "../" .. path:sub(#root + 1) end
  return path
end

local function save_playlist(pl)
  pcall(fs.mkdir, "sd:/music")
  pcall(fs.mkdir, PL_DIR)
  local out = { "#EXTM3U" }
  for _, t in ipairs(pl.tracks or {}) do
    out[#out + 1] = string.format("#EXTINF:%d,%s - %s", floor((t.dur_ms or 0) / 1000),
                                  nz(t.artist) or "Unknown artist", nz(t.title) or clean_title(t.name))
    out[#out + 1] = pl.path:sub(1, #PL_DIR) == PL_DIR and rel_to_pl_dir(t.path) or t.path
  end
  local ok = fs.write(pl.path, table.concat(out, "\n") .. "\n")
  if not ok then ui.toast("Couldn't save " .. pl.name, 2000) end
  return ok
end

local function sort_playlists()
  table.sort(playlists, function(a, b) return a.name:lower() < b.name:lower() end)
end

local function find_playlist(name)
  for _, pl in ipairs(playlists) do if pl.name:lower() == name:lower() then return pl end end
end

local function new_playlist(name, list)
  name = (name or ""):gsub("[/\\:%*%?\"<>|]", ""):gsub("^%s+", ""):gsub("%s+$", "")
  if name == "" then ui.toast("Give the playlist a name", 1500); return end
  local pl = find_playlist(name)
  if pl and list and #list > 0
     and not ui.confirm("Replace playlist?", "\"" .. pl.name .. "\" already exists. Replace its songs?") then return end
  if not pl then
    pl = { name = name, path = PL_DIR .. "/" .. name .. ".m3u", tracks = {} }
    playlists[#playlists + 1] = pl
    sort_playlists()
  end
  pl.tracks = {}
  for i, t in ipairs(list or {}) do pl.tracks[i] = t end
  if save_playlist(pl) then ui.toast("Saved playlist " .. pl.name .. " (" .. plural(#pl.tracks, "song") .. ")", 1800) end
  update_nav()
  refresh_view()
  return pl
end

-- The name row: a field under the heading, for naming a playlist.
local function ask_name(placeholder, fn)
  naming = fn
  name_field:set_placeholder(placeholder)
  name_field:set_text("")
  name_row:show()
  name_field:focus()
end

local function close_name()
  naming = nil
  name_row:hide(true)
  if section == ALBUMS and not (drill_album or drill_artist or drill_list) then album_grid:focus() else item_list:focus() end
end

-- ---- library stage rendering ----

local function matches(a, b)
  if query == "" then return true end
  local q = query:lower()
  return (a and a:lower():find(q, 1, true)) or (b and b:lower():find(q, 1, true))
end

local function track_row(t, prefix)
  local ttl = nz(t.title) or clean_title(t.name)
  local art = nz(t.artist) or "Unknown artist"
  local active = (cur_t == t)
  local lead = active and ((state == "playing" and I.play or I.pause) .. "  ") or (prefix or "")
  return {
    title = lead .. ttl,
    sub   = t.missing and "Missing: " .. t.path or (art .. (nz(t.album) and (" · " .. t.album) or "")),
    hint  = t.dur_ms and mmss(t.dur_ms) or "",
    pic   = get_pic(dir_art[t.dir], 40),
  }
end

local function track_items(list, numbered, f2)
  local items = {}
  for i, t in ipairs(list) do
    if matches(nz(t.title) or t.name, f2 and f2(t) or t.artist) then
      filtered[#filtered + 1] = t
      items[#items + 1] = track_row(t, numbered and string.format("%2d   ", i) or nil)
    end
  end
  return items
end

local function show_list(items)
  album_grid:hide(true)
  item_list:show()
  item_list:set_items(items)
end

refresh_view = function()
  filtered = {}
  local in_drill = (drill_album or drill_artist or drill_list) ~= nil
  if back_btn then back_btn:hide(not in_drill) end
  if playall_btn then playall_btn:hide(section == QUEUE or (section == PLAYLISTS and not in_drill)) end

  if drill_album then
    s.heading = drill_album.name
    s.meta    = drill_album.artist .. " · " .. plural(#drill_album.tracks, "song")
    return show_list(track_items(drill_album.tracks, true))
  end
  if drill_artist then
    s.heading = drill_artist.name
    s.meta    = plural(#drill_artist.albums, "album") .. " · " .. plural(#drill_artist.tracks, "song")
    return show_list(track_items(drill_artist.tracks, false, function(t) return t.album end))
  end
  if drill_list then
    local list = drill_list.tracks or load_playlist(drill_list)
    s.heading = drill_list.name
    s.meta    = plural(#list, "song") .. "  ·  A add · Del remove"
    item_list:set_empty("Empty playlist: press A on a song to add it")
    return show_list(track_items(list, true))
  end

  if section == SONGS then
    s.heading = "Songs"
    s.meta    = plural(#songs, "song")
    item_list:set_empty("No songs in sd:/music")
    show_list(track_items(songs, false))
  elseif section == ALBUMS then
    album_grid:show()
    item_list:hide(true)
    s.heading = "Albums"
    s.meta    = plural(#albums, "album")
    local items = {}
    for _, al in ipairs(albums) do
      if matches(al.name, al.artist) then
        filtered[#filtered + 1] = al
        items[#items + 1] = { title = al.name, sub = al.artist, pic = get_pic(al.art, 160), icon = I.disc }
      end
    end
    album_grid:set_items(items)
  elseif section == ARTISTS then
    s.heading = "Artists"
    s.meta    = plural(#artists, "artist")
    item_list:set_empty("No artists")
    local items = {}
    for _, ar in ipairs(artists) do
      if matches(ar.name, "") then
        filtered[#filtered + 1] = ar
        items[#items + 1] = {
          title = ar.name,
          sub   = plural(#ar.albums, "album") .. " · " .. plural(#ar.tracks, "song"),
          hint  = I.right,
        }
      end
    end
    show_list(items)
  elseif section == PLAYLISTS then
    s.heading = "Playlists"
    s.meta    = plural(#playlists, "playlist") .. "  ·  N new · Del delete"
    item_list:set_empty("No playlists: N makes one, Ctrl+S saves the queue")
    local items = {}
    for _, pl in ipairs(playlists) do
      if matches(pl.name, "") then
        filtered[#filtered + 1] = pl
        local n = pl.tracks and plural(#pl.tracks, "song") or ".m3u"
        items[#items + 1] = { title = I.list .. "  " .. pl.name, sub = n, hint = I.right }
      end
    end
    show_list(items)
  else
    s.heading = "Queue"
    s.meta    = plural(#queue, "song") .. (#queue > 0 and "  ·  Ctrl+S save · Del remove" or "")
    item_list:set_empty("The queue is empty: play a song or an album")
    local items = {}
    for i, t in ipairs(queue) do
      filtered[#filtered + 1] = i
      items[#items + 1] = track_row(t, string.format("%2d   ", i))
    end
    show_list(items)
  end
end

local function focus_stage()
  if section == ALBUMS and not (drill_album or drill_artist or drill_list) then album_grid:focus() else item_list:focus() end
end

local function select_section(idx)
  section = idx
  drill_album, drill_artist, drill_list = nil, nil, nil
  if nav_list then nav_list:select(idx) end
  refresh_view()
end

local function go_back()
  if naming then close_name(); return true end
  if drill_album or drill_artist or drill_list then
    drill_album, drill_artist, drill_list = nil, nil, nil
    refresh_view()
    focus_stage()
    return true
  end
end

-- The song under the cursor (nil when the row isn't a song).
local function selected_track()
  if section == ALBUMS and not drill_album then return nil end
  local i = item_list:selected()
  local it = i and filtered[i]
  if section == QUEUE and not (drill_album or drill_artist or drill_list) then return queue[it or 0] end
  if type(it) == "table" and it.path then return it end
end

local function add_to_playlist()
  local t = selected_track()
  if not t then ui.toast("Select a song first", 1200); return end
  local choices = {}
  for i = 1, math.min(#playlists, 6) do choices[i] = I.list .. "  " .. playlists[i].name end
  choices[#choices + 1] = I.plus .. "  New playlist…"
  local c = ui.dialog("Add to playlist", nz(t.title) or clean_title(t.name), choices)
  if not c then return end
  if c > math.min(#playlists, 6) then
    ask_name("Name for the new playlist, then Enter", function(name) new_playlist(name, { t }) end)
    return
  end
  local pl = playlists[c]
  if not pl.tracks then load_playlist(pl) end
  pl.tracks[#pl.tracks + 1] = t
  if save_playlist(pl) then ui.toast("Added to " .. pl.name, 1200) end
  refresh_view()
end

local function delete_selected()
  local i = item_list:selected()
  if not i then return end
  if drill_list then
    local t = filtered[i]
    for k, e in ipairs(drill_list.tracks or {}) do
      if e == t then table.remove(drill_list.tracks, k); break end
    end
    save_playlist(drill_list)
    refresh_view()
    item_list:select(math.min(i, #filtered))
  elseif section == PLAYLISTS and not (drill_album or drill_artist) then
    local pl = filtered[i]
    if not pl or not ui.confirm("Delete playlist", "Delete \"" .. pl.name .. "\"? The songs stay.") then return end
    pcall(fs.remove, pl.path)
    for k, e in ipairs(playlists) do if e == pl then table.remove(playlists, k); break end end
    update_nav()
    refresh_view()
  elseif section == QUEUE and not (drill_album or drill_artist) then
    local qi = filtered[i]
    if not qi then return end
    if qi == qpos then if stream then stream:close(); stream = nil end; cur_t = nil; state = "stopped"; qpos = 0
    elseif qi < qpos then qpos = qpos - 1 end
    table.remove(queue, qi)
    update_nav()
    update_player_bar()
    refresh_view()
  end
end

-- ---- library scan ----
local function scan_dir(dir, depth, root)
  if depth > 4 then return end
  local ok, ents = pcall(fs.list, dir)
  if not ok or not ents then return end
  for _, e in ipairs(ents) do
    local full = dir .. "/" .. e.name
    if e.name:sub(1, 1) == "." then
      -- hidden: macOS "._song.flac" AppleDouble files, .Trashes, .Spotlight
    elseif e.dir then
      scan_dir(full, depth + 1, root)
    else
      local ext = ext_of(e.name)
      if AUDIO_EXT[ext] then
        local tags = audio.tags(full) or {}
        -- Untagged files: <root>/Artist/Album/01 Song.flac names the artist and album.
        local rel = full:sub(#root + 2)
        local f_artist, f_album = rel:match("^([^/]+)/([^/]+)/[^/]+$")
        local t = {
          path = full, name = e.name, dir = dir, ext = ext,
          title = tags.title, artist = nz(tags.artist) or f_artist, album = nz(tags.album) or f_album,
          dur_ms = tags.ms,
        }
        tracks[#tracks + 1] = t
        by_path[full:lower()] = t
      elseif LIST_EXT[ext] then
        playlists[#playlists + 1] = { name = strip_ext(e.name), path = full }
      elseif IMG_EXT[ext] then
        local stem = strip_ext(e.name):lower()
        if ART_NAMES[stem] and not dir_art[dir] then dir_art[dir] = full end
      end
    end
  end
end

local function scan()
  tracks, by_path, albums, artists, songs, dir_art, playlists = {}, {}, {}, {}, {}, {}, {}
  for _, r in ipairs(ROOTS) do scan_dir(r, 0, r) end
  local amap, armap = {}, {}
  for _, t in ipairs(tracks) do
    songs[#songs + 1] = t
    local aname = nz(t.album) or base_of(t.dir)
    local arname = nz(t.artist) or "Unknown artist"
    local akey = aname:lower() .. "|" .. t.dir:lower()
    local al = amap[akey]
    if not al then
      al = { name = aname, artist = arname, dir = t.dir, art = dir_art[t.dir], tracks = {} }
      amap[akey] = al
      albums[#albums + 1] = al
    end
    al.tracks[#al.tracks + 1] = t
    local ar = armap[arname:lower()]
    if not ar then
      ar = { name = arname, albums = {}, tracks = {}, _amap = {} }
      armap[arname:lower()] = ar
      artists[#artists + 1] = ar
    end
    ar.tracks[#ar.tracks + 1] = t
    if not ar._amap[al] then ar._amap[al] = true; ar.albums[#ar.albums + 1] = al end
  end
  table.sort(albums, function(a, b) return sort_key(a.name) < sort_key(b.name) end)
  table.sort(artists, function(a, b) return sort_key(a.name) < sort_key(b.name) end)
  table.sort(songs, function(a, b)
    return sort_key(nz(a.title) or clean_title(a.name)) < sort_key(nz(b.title) or clean_title(b.name))
  end)
  for _, al in ipairs(albums) do table.sort(al.tracks, function(a, b) return a.name:lower() < b.name:lower() end) end
  sort_playlists()
  for _, pl in ipairs(playlists) do load_playlist(pl) end
  update_nav()
  refresh_view()
  update_player_bar()
end

-- ---- responsive layout ----
local function on_resize(_, w)
  local narrow = w < 760
  if split_w then split_w.left:hide(w < 680) end
  if shuf_btn then shuf_btn:hide(narrow) end
  if rep_btn then rep_btn:hide(narrow) end
  local vb = win and win:find("volbox")
  if vb then vb:hide(narrow) end
end

local function cycle_repeat()
  rep_mode = rep_mode == "off" and "all" or rep_mode == "all" and "one" or "off"
  kv.set("repeat", rep_mode); update_player_bar()
  ui.toast(rep_mode == "off" and "Repeat off" or rep_mode == "all" and "Repeat all" or "Repeat one", 900)
end
local function toggle_shuffle()
  shuffle = not shuffle; kv.set("shuffle", shuffle); update_player_bar()
  ui.toast(shuffle and "Shuffle on" or "Shuffle off", 900)
end

-- ---- window: sidebar + stage, then the player bar ----
win = ui.window{ title = "Music", on_resize = on_resize,
  ui.split{ id = "split", ratio = 0.22, grow = 1,
    ui.list{ id = "nav", items = s.bind.nav,
             on_select = function(_, i) select_section(i) end,
             on_activate = function(_, i) select_section(i); focus_stage() end },
    ui.column{ grow = 1, gap = 6,
      ui.row{ gap = 10,
        ui.button{ id = "backbtn", I.left, hint = "Esc", hidden = true, on_press = go_back },
        ui.text{ s.bind.heading, style = "title" },
        ui.text{ s.bind.meta, style = "small", grow = 1, ellipsis = true },
        ui.button{ id = "playall", I.play .. "  Play", on_press = function()
          if drill_album then play_list(drill_album.tracks, 1)
          elseif drill_artist then play_list(drill_artist.tracks, 1)
          elseif drill_list then play_list(drill_list.tracks or {}, 1)
          elseif #songs > 0 then play_list(songs, 1) end
        end },
        ui.field{ id = "filter", width = 24, placeholder = I.search .. "  Filter",
                  on_change = function(_, txt) query = txt or ""; refresh_view() end,
                  on_submit = function() focus_stage() end },
      },
      ui.row{ id = "namerow", gap = 10, hidden = true,
        ui.field{ id = "plname", grow = 1, placeholder = "Playlist name",
                  on_submit = function(_, txt)
                    local fn = naming
                    close_name()
                    if fn then fn(txt) end
                  end },
        ui.button{ I.close, hint = "Esc", on_press = close_name },
      },
      ui.divider{},
      ui.list{ id = "ilist", rich = true, grow = 1, focus = true, empty = "No songs in sd:/music",
               on_activate = function(_, i)
                 local it = filtered[i]
                 if not it then return end
                 if drill_album or drill_artist or drill_list or section == SONGS then play_list(filtered, i)
                 elseif section == ARTISTS then drill_artist = it; refresh_view()
                 elseif section == PLAYLISTS then drill_list = it; refresh_view()
                 elseif section == QUEUE then play_at(it) end
               end },
      ui.grid_view{ id = "agrid", grow = 1, tile_w = 168, tile_h = 214, hidden = true, empty = "No albums",
                    on_activate = function(_, i)
                      if filtered[i] then drill_album = filtered[i]; refresh_view(); item_list:focus() end
                    end },
    },
  },
  -- Player bar: now playing | transport over the seek bar | volume
  ui.row{ bg = "surface", pad = 14, gap = 24, border = 1,
    ui.column{ width = 26, gap = 2,
      ui.text{ s.bind.now_title, style = "title", ellipsis = true },
      ui.text{ s.bind.now_artist, style = "small", ellipsis = true },
    },
    ui.column{ grow = 1, gap = 8,
      ui.row{ gap = 12, align = "center",
        ui.button{ id = "shufbtn", I.shuffle, hint = "", on_press = toggle_shuffle },
        ui.button{ I.prev, hint = "", on_press = prev_track },
        ui.button{ id = "playbtn", I.play, hint = "", on_press = toggle_play },
        ui.button{ I.next, hint = "", on_press = next_track },
        ui.button{ id = "repbtn", I.loop, hint = "", on_press = cycle_repeat },
      },
      ui.row{ gap = 14,
        ui.text{ s.bind.elapsed, style = "small" },
        ui.slider{ id = "seek", grow = 1, min = 0, max = 1000, value = 0,
                   on_change = function(_, ms) if stream then stream:seek(ms); pos_ms = ms end end },
        ui.text{ s.bind.total, style = "small" },
      },
    },
    ui.row{ id = "volbox", width = 18, gap = 12,
      ui.text{ I.vol_up, style = "small" },
      ui.slider{ id = "vol", grow = 1, min = 0, max = 100, value = vol,
                 on_change = function(_, v) vol = v; audio.volume(v) end },
    },
  },
}

split_w      = win:find("split")
nav_list     = win:find("nav")
album_grid   = win:find("agrid")
item_list    = win:find("ilist")
play_btn     = win:find("playbtn")
shuf_btn     = win:find("shufbtn")
rep_btn      = win:find("repbtn")
seek_sl      = win:find("seek")
vol_sl       = win:find("vol")
back_btn     = win:find("backbtn")
playall_btn  = win:find("playall")
name_row     = win:find("namerow")
name_field   = win:find("plname")
filter_field = win:find("filter")

local function cmd(id, title, keys, fn, hidden) win:command{ id = id, title = title, keys = keys, fn = fn, hidden = hidden } end
cmd("rescan", "Rescan library", "Ctrl+R", scan)
for idx, lbl in ipairs(SECTION_NAMES) do
  cmd("tab_" .. idx, "Show " .. lbl, "Ctrl+" .. idx, function() select_section(idx); focus_stage() end)
end
cmd("back", "Back", "Esc", function() go_back() end, true)
cmd("play", "Play / pause", "Space", toggle_play)
cmd("prev", "Previous track", "Ctrl+Left", prev_track)
cmd("next", "Next track", "Ctrl+Right", next_track)
cmd("seek_back", "Back 10 s", "Ctrl+Down", function()
  if stream then pos_ms = max(0, pos_ms - 10000); stream:seek(pos_ms); update_player_bar() end
end)
cmd("seek_fwd", "Forward 10 s", "Ctrl+Up", function()
  if stream then pos_ms = math.min(dur_ms, pos_ms + 10000); stream:seek(pos_ms); update_player_bar() end
end)
cmd("shuffle", "Toggle shuffle", "Ctrl+H", toggle_shuffle)
cmd("repeat", "Cycle repeat", "Ctrl+L", cycle_repeat)
cmd("filter", "Filter", "Ctrl+F", function() filter_field:focus() end)
cmd("vol_up", "Volume up", "Ctrl++", function() vol = math.min(100, vol + 5); audio.volume(vol); update_player_bar() end)
cmd("vol_down", "Volume down", "Ctrl+-", function() vol = max(0, vol - 5); audio.volume(vol); update_player_bar() end)
cmd("add_pl", "Add song to playlist", "a", add_to_playlist)
cmd("new_pl", "New playlist", "n", function()
  ask_name("Name for the new playlist, then Enter", function(name)
    local pl = new_playlist(name, {})
    if pl then select_section(PLAYLISTS); drill_list = pl; refresh_view(); item_list:focus() end
  end)
end)
cmd("save_queue", "Save queue as playlist", "Ctrl+S", function()
  if #queue == 0 then ui.toast("The queue is empty", 1200); return end
  ask_name("Save the queue as playlist…", function(name) new_playlist(name, queue) end)
end)
cmd("delete", "Remove from playlist / queue", "Del", delete_selected)

function on_command(id, arg)
  if id == "open" and arg then
    ui.show()
    if LIST_EXT[ext_of(arg)] then
      local pl = { name = strip_ext(base_of(arg)), path = arg }
      local list = load_playlist(pl)
      if #list == 0 then ui.toast("Empty playlist", 1500); return end
      play_list(list, 1)
    else
      local t = by_path[arg:lower()] or { path = arg, name = base_of(arg), dir = dir_of(arg) }
      play_list({ t }, 1)
    end
  elseif id == "rescan" then scan()
  elseif id == "toggle" then toggle_play() end
end

update_nav()
timer.after(0, scan)
timer.every(500, function()
  if stream and state == "playing" then
    pos_ms = stream:position() or pos_ms
    dur_ms = stream:duration() or dur_ms
    update_player_bar()
  end
end)
