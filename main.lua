-- Music (v3.0): a keyboard-first FLAC / MP3 / WAV player with a real library.
--
--  * Library tabs: Songs, Albums, Artists, Playlists (M3U8 / M3U / M4U) and the
--    play Queue; Enter opens an album, artist or playlist, "← Back" (or
--    Backspace) returns. Ctrl+F filters whatever is listed.
--  * Album art: embedded pictures (ID3v2 APIC / PIC, FLAC PICTURE) or a
--    cover.jpg / folder.jpg / front.jpg next to the tracks, drawn on the canvas
--    as the big now-playing cover, album and artist art, and thumbnails
--    (ui.picture + c:image; API level 4). Tracks without art get a generated
--    cover.
--  * A play queue built from where you started playing (album, artist,
--    playlist, songs), with Play next (N), Add to queue (A), Remove (X),
--    shuffle (H), repeat off / all / one (L), sleep timer (T), seek, volume.
--  * Tags and art locations are cached in data:/library.v3, so a rescan only
--    reads new or changed files; the queue survives restarts.
-- Wide windows: the library beside a canvas that previews the selected album /
-- artist / playlist (or shows Now playing) with a mini player. Narrow panes:
-- a compact player above the library. Overlay corners: just the player.
local ui    = require "tb.ui"
local audio = require "tb.audio"
local fs    = require "tb.fs"
local timer = require "tb.timer"
local kv    = require "tb.kv"

local floor, min, max, sin = math.floor, math.min, math.max, math.sin

local ROOTS = { "sd:/music", "home:/music" }
local CACHE = "data:/library.v3"
local QUEUE_FILE = "data:/queue.v3"
local PLAY = "\u{F04B}"          -- LVGL symbols in the body / small fonts
local SHUF = "\u{F074}"
local BACK = "\u{2190}"

local s = ui.state{ rows = {}, status = "" }

-- ---- small helpers -------------------------------------------------------------------------

local function mmss(ms)
  ms = floor((ms or 0) / 1000)
  return string.format("%d:%02d", ms // 60, ms % 60)
end

-- Ellipsize str to px in a canvas font (measured; results cached per frame size).
local fits, fit_n = {}, 0
local function fit(str, px, font)
  str = str or ""
  font = font or "body"
  px = floor(px)
  if px <= 0 then return "" end
  local key = font .. px .. "\0" .. str
  local v = fits[key]
  if v then return v end
  if ui.text_width(str, font) <= px then v = str
  else
    local n = utf8.len(str) or #str
    local lo, hi = 0, n - 1                 -- the most characters that fit with the ellipsis
    while lo < hi do
      local mid = (lo + hi + 1) // 2
      local cut = utf8.offset(str, mid + 1) or (mid + 1)
      if ui.text_width(str:sub(1, cut - 1) .. "…", font) <= px then lo = mid else hi = mid - 1 end
    end
    v = lo > 0 and (str:sub(1, (utf8.offset(str, lo + 1) or (lo + 1)) - 1):gsub("%s+$", "") .. "…") or ""
  end
  fit_n = fit_n + 1
  if fit_n > 400 then fits, fit_n = {}, 0 end
  fits[key] = v
  return v
end

local function nz(v) if v and v ~= "" then return v end end
local function strip_ext(name) return (name:gsub("%.[^%.]+$", "")) end
local function ext_of(name) return (name:lower():match("%.([^%.]+)$") or "") end
local function dir_of(path) return path:match("^(.*)/[^/]+$") or path end
local function base_of(path) return path:match("([^/]+)$") or path end
local function clean(v) return v and (v:gsub("[\t\r\n]", " ")) or "" end
local function plural(n, word) return n .. " " .. word .. (n == 1 and "" or "s") end

-- "The Beatles" sorts as "beatles"; numbers inside names sort by value.
local function sort_key(str)
  str = (str or ""):lower():gsub("^the%s+", "")
  return (str:gsub("%d+", function(d) return string.format("%08d", tonumber(d) or 0) end))
end

local AUDIO_EXT = { flac = true, mp3 = true, wav = true }
local PL_EXT    = { m3u8 = true, m3u = true, m4u = true }
local ART_NAMES = { cover = 1, folder = 2, front = 3, album = 4, albumart = 5, albumartsmall = 9 }
local IMG_EXT   = { jpg = true, jpeg = true, png = true, bmp = true }

-- ---- embedded album art (read with ranged tb.fs.read) --------------------------------------

local probe_art
do
local function be32(str, i)
  local a, b, c, d = str:byte(i, i + 3)
  return ((a or 0) << 24) | ((b or 0) << 16) | ((c or 0) << 8) | (d or 0)
end
local function syncsafe(str, i)
  local a, b, c, d = str:byte(i, i + 3)
  return (((a or 0) & 0x7F) << 21) | (((b or 0) & 0x7F) << 14) | (((c or 0) & 0x7F) << 7) | ((d or 0) & 0x7F)
end

-- A reader with a 4 KB window: tag walks cost a few storage round trips.
local function reader(path)
  local buf, boff = "", -1
  return function(off, n)
    if boff >= 0 and off >= boff and off + n <= boff + #buf then return buf:sub(off - boff + 1, off - boff + n) end
    local ok, got = pcall(fs.read, path, off, max(n, 4096))
    buf, boff = (ok and got) or "", off
    return buf:sub(1, n)
  end
end

-- Past a NUL-terminated string in ID3 text encoding enc (1, 2: UTF-16).
local function skip_str(str, i, enc)
  if enc == 1 or enc == 2 then
    while i + 1 <= #str do
      if str:byte(i) == 0 and str:byte(i + 1) == 0 then return i + 2 end
      i = i + 2
    end
    return nil
  end
  local z = str:find("\0", i, true)
  return z and z + 1
end

local function is_picture(head)
  return head:sub(1, 2) == "\255\216" or head:sub(1, 4) == "\137PNG" or head:sub(1, 2) == "BM"
end

-- ID3v2.2-2.4: the front cover (else the first picture) -> offset, length.
local function id3_art(get)
  local h = get(0, 10)
  if #h < 10 or h:sub(1, 3) ~= "ID3" then return nil end
  local ver, flags = h:byte(4), h:byte(6)
  if ver < 2 or ver > 4 then return nil end
  if ver < 4 and flags & 0x80 ~= 0 then return nil end      -- unsynchronised: offsets aren't the bytes
  local stop = 10 + syncsafe(h, 7)
  local pos = 10
  if ver >= 3 and flags & 0x40 ~= 0 then
    local e = get(10, 4)
    pos = pos + (ver == 4 and syncsafe(e, 1) or be32(e, 1) + 4)
  end
  local hsz = ver == 2 and 6 or 10
  local best
  for _ = 1, 256 do
    if pos + hsz > stop then break end
    local fh = get(pos, hsz)
    if #fh < hsz or fh:byte(1) == 0 then break end
    local id, fsz, fl
    if ver == 2 then
      id, fsz, fl = fh:sub(1, 3), (fh:byte(4) << 16) | (fh:byte(5) << 8) | fh:byte(6), 0
    else
      id, fsz, fl = fh:sub(1, 4), ver == 4 and syncsafe(fh, 5) or be32(fh, 5), fh:byte(10)
    end
    if fsz <= 0 or pos + hsz + fsz > stop then break end
    if id == "APIC" or id == "PIC" then
      local skip, ok = 0, true
      if ver == 4 then
        if fl & 0x4E ~= 0 then ok = false end              -- grouped, compressed, encrypted, unsync
        if fl & 0x01 ~= 0 then skip = 4 end                -- data length indicator
      elseif ver == 3 and fl & 0xE0 ~= 0 then ok = false end
      if ok then
        local b = get(pos + hsz + skip, min(fsz - skip, 600))
        local enc, ptype, i = b:byte(1), nil, nil
        if ver == 2 then ptype, i = b:byte(5), 6
        else
          local z = b:find("\0", 2, true)
          if z then ptype, i = b:byte(z + 1), z + 2 end
        end
        if i then i = skip_str(b, i, enc) end
        if i and i <= #b then
          local off, len = pos + hsz + skip + i - 1, fsz - skip - (i - 1)
          if len > 16 and is_picture(get(off, 4)) and (not best or (ptype == 3 and best[3] ~= 3)) then
            best = { off, len, ptype }
          end
          if best and best[3] == 3 then break end
        end
      end
    end
    pos = pos + hsz + fsz
  end
  if best then return best[1], best[2] end
end

-- FLAC METADATA_BLOCK_PICTURE: the front cover, else the first picture.
local function flac_art(get)
  if get(0, 4) ~= "fLaC" then return nil end
  local pos, best = 4, nil
  for _ = 1, 64 do
    local bh = get(pos, 4)
    if #bh < 4 then break end
    local last, typ = bh:byte(1) & 0x80 ~= 0, bh:byte(1) & 0x7F
    local len = (bh:byte(2) << 16) | (bh:byte(3) << 8) | bh:byte(4)
    if typ == 6 and len > 32 then
      local b = get(pos + 4, min(len, 2048))
      local ptype, ml = be32(b, 1), be32(b, 5)
      local i = 9 + ml
      local dl = be32(b, i)
      i = i + 4 + dl + 16
      if i + 3 <= #b then
        local dlen, off = be32(b, i), pos + 4 + i + 3
        if dlen > 16 and off + dlen <= pos + 4 + len and (not best or (ptype == 3 and best[3] ~= 3)) then
          best = { off, dlen, ptype }
        end
        if best and best[3] == 3 then break end
      end
    end
    if last then break end
    pos = pos + 4 + len
  end
  if best then return best[1], best[2] end
end

probe_art = function(t)
  local get = reader(t.path)
  local ok, off, len
  if t.ext == "flac" then ok, off, len = pcall(flac_art, get)
  elseif t.ext == "mp3" then ok, off, len = pcall(id3_art, get) end
  if ok and off then t.art_off, t.art_len = off, len else t.art_off = false end
end
end

-- ---- library -------------------------------------------------------------------------------

local tracks    = {}     -- every track: { path, name, dir, size, ext, title, artist, album, year, num, genre, art_off, art_len }
local by_path   = {}     -- lower-case path -> track
local albums    = {}     -- { key, name, artist, year, genre, tracks, dir }
local artists   = {}     -- { name, albums, tracks }
local playlists = {}     -- { path, name, tracks (loaded on demand) }
local dir_art   = {}     -- directory -> picture path (cover.jpg ...)
local songs     = {}     -- tracks by title (the Songs tab)
local scanning, scanned = false, false
local tag_left = 0

local function display_title(t) return nz(t.title) or strip_ext(t.name) end
local function display_artist(t) return nz(t.artist) or "Unknown artist" end

-- Where a track's art is: { path, off, len } or nil.
local function art_of_track(t)
  if not t then return nil end
  if t.art_off then return { t.path, t.art_off, t.art_len } end
  local d = dir_art[t.dir] or dir_art[dir_of(t.dir)]
  if d then return { d, 0, 0 } end
end

local function art_of_album(a)
  if a.art ~= nil then return a.art or nil end
  for _, t in ipairs(a.tracks) do
    if t.art_off then a.art = { t.path, t.art_off, t.art_len }; return a.art end
  end
  local d = dir_art[a.dir] or dir_art[dir_of(a.dir)]
  a.art = d and { d, 0, 0 } or false
  return a.art or nil
end

local function read_tags(t)
  if t.tagged then return end
  t.tagged = true
  local ok, tg = pcall(audio.tags, t.path)
  if ok and tg then
    t.title, t.artist, t.album, t.year, t.genre = nz(tg.title), nz(tg.artist), nz(tg.album), nz(tg.year), nz(tg.genre)
    t.num = tonumber((tg.track or ""):match("^%s*(%d+)"))
    if t.year then t.year = t.year:match("^(%d%d%d%d)") or t.year end
  end
  if t.art_off == nil then probe_art(t) end
end

local function load_cache()
  local ok, txt = pcall(fs.read, CACHE)
  local c = {}
  if not ok or not txt then return c end
  for line in txt:gmatch("[^\n]+") do
    local f = {}
    for v in (line .. "\t"):gmatch("([^\t]*)\t") do f[#f + 1] = v end
    if #f >= 10 then c[f[1]] = f end
  end
  return c
end

local function save_cache()
  local out = {}
  for _, t in ipairs(tracks) do
    if t.tagged and t.art_off ~= nil then
      out[#out + 1] = table.concat({ t.path, tostring(t.size), clean(t.title), clean(t.artist), clean(t.album),
        clean(t.year), t.num and tostring(t.num) or "", clean(t.genre),
        t.art_off and tostring(t.art_off) or "-", t.art_len and tostring(t.art_len) or "" }, "\t")
    end
  end
  pcall(fs.write, CACHE, table.concat(out, "\n") .. "\n")
end

local function from_cache(t, f)
  if tonumber(f[2]) ~= t.size then return false end
  t.title, t.artist, t.album, t.year, t.genre = nz(f[3]), nz(f[4]), nz(f[5]), nz(f[6]), nz(f[8])
  t.num = tonumber(f[7])
  if f[9] == "-" then t.art_off = false else t.art_off, t.art_len = tonumber(f[9]), tonumber(f[10]) end
  t.tagged = true
  return true
end

local function scan_dir(dir, depth, seen, out_pl)
  if depth > 5 then return end
  local ok, list = pcall(fs.list, dir)
  if not ok or not list then return end
  local best_art
  for _, e in ipairs(list) do
    local full = dir .. "/" .. e.name
    if e.dir then
      if e.name:sub(1, 1) ~= "." then scan_dir(full, depth + 1, seen, out_pl) end
    else
      local ext = ext_of(e.name)
      local key = full:lower()
      if PL_EXT[ext] and not seen[key] then
        seen[key] = true
        out_pl[#out_pl + 1] = { path = full, name = strip_ext(e.name) }
      elseif AUDIO_EXT[ext] and not seen[key] and e.name:sub(1, 2) ~= "._" then
        seen[key] = true
        local t = { path = full, name = e.name, dir = dir, size = e.size or 0, ext = ext }
        tracks[#tracks + 1] = t
        by_path[key] = t
      elseif IMG_EXT[ext] then
        local rank = ART_NAMES[strip_ext(e.name):lower()]
        if rank and (not best_art or rank < best_art[1]) then best_art = { rank, full } end
      end
    end
  end
  if best_art then dir_art[dir] = best_art[2] end
end

-- A "CD1" / "Disc 2" folder belongs to the album folder above it.
local function album_dir(dir)
  local b = base_of(dir):lower()
  if b:match("^cd%s*%d+$") or b:match("^dis[ck]%s*%d+$") then return dir_of(dir) end
  return dir
end

local function by_track_order(a, b)
  if (a.num or 9999) ~= (b.num or 9999) then return (a.num or 9999) < (b.num or 9999) end
  return (a.pkey or a.path) < (b.pkey or b.path)
end

local function build_index()
  local amap, armap = {}, {}
  albums, artists, songs = {}, {}, {}
  for i, t in ipairs(tracks) do
    t.pkey = sort_key(t.path)
    t.tkey = sort_key(display_title(t))
    songs[i] = t
    local adir = album_dir(t.dir)
    local key = (t.album and t.album:lower() or "") .. "\0" .. adir:lower()
    local a = amap[key]
    if not a then
      local name = t.album
      if not name then
        local is_root = false
        for _, r in ipairs(ROOTS) do if adir == r then is_root = true end end
        name = is_root and "Unknown album" or base_of(adir)
      end
      a = { key = key, name = name, dir = adir, tracks = {}, counts = {} }
      amap[key] = a
      albums[#albums + 1] = a
    end
    a.tracks[#a.tracks + 1] = t
    local ar = display_artist(t)
    a.counts[ar] = (a.counts[ar] or 0) + 1
    a.year = a.year or t.year
    a.genre = a.genre or t.genre
    t.album_ref = a
    local arr = armap[ar]
    if not arr then
      arr = { name = ar, albums = {}, aset = {}, tracks = {} }
      armap[ar] = arr
      artists[#artists + 1] = arr
    end
    arr.tracks[#arr.tracks + 1] = t
    if not arr.aset[a] then arr.aset[a] = true; arr.albums[#arr.albums + 1] = a end
  end
  table.sort(songs, function(a, b) return a.tkey < b.tkey end)
  for _, a in ipairs(albums) do
    a.skey = sort_key(a.name)
    table.sort(a.tracks, by_track_order)
    local top, n, distinct = nil, 0, 0
    for name, c in pairs(a.counts) do
      distinct = distinct + 1
      if c > n then top, n = name, c end
    end
    a.artist = (distinct > 1 and n * 2 <= #a.tracks) and "Various artists" or top
    a.counts, a.art = nil, nil
  end
  table.sort(albums, function(x, y) return x.skey < y.skey end)
  for _, ar in ipairs(artists) do ar.skey = sort_key(ar.name) end
  table.sort(artists, function(x, y)
    if (x.name == "Unknown artist") ~= (y.name == "Unknown artist") then return y.name == "Unknown artist" end
    return x.skey < y.skey
  end)
  for _, ar in ipairs(artists) do
    ar.aset = nil
    table.sort(ar.albums, function(x, y)
      if (x.year or "") ~= (y.year or "") then return (x.year or "9999") < (y.year or "9999") end
      return x.skey < y.skey
    end)
    table.sort(ar.tracks, function(x, y)
      if x.album_ref ~= y.album_ref then return x.album_ref.skey < y.album_ref.skey end
      return by_track_order(x, y)
    end)
  end
end

-- An entry of a playlist (or an opened file): the library's track if it has
-- one (tags and art), else a new one whose tags are read when played.
local function track_for(path)
  local t = by_path[path:lower()]
  if t then return t end
  local name = base_of(path)
  t = { path = path, name = name, dir = dir_of(path), size = 0, ext = ext_of(name) }
  local st = fs.stat(path)
  if st then t.size = st.size or 0 end
  return t
end

local function resolve_pl_entry(pl_dir, line)
  line = line:gsub("\\", "/")
  if line:match("^[a-zA-Z]+:/") then return line end
  if line:sub(1, 4) == "/sd/" then return "sd:/" .. line:sub(5) end
  if line:sub(1, 1) == "/" then return "sd:/" .. line:sub(2) end
  local parts = {}
  for seg in (pl_dir .. "/" .. line):gmatch("[^/]+") do
    if seg == ".." then if #parts > 1 then parts[#parts] = nil end
    elseif seg ~= "." then parts[#parts + 1] = seg end
  end
  return table.concat(parts, "/")
end

local function load_playlist(pl)
  if pl.tracks then return pl.tracks end
  local ok, txt = pcall(fs.read, pl.path)
  pl.tracks = {}
  if not ok or not txt then pl.err = "Can't read this playlist"; return pl.tracks end
  if txt:sub(1, 3) == "\239\187\191" then txt = txt:sub(4) end
  local base = dir_of(pl.path)
  local pending
  for raw in (txt .. "\n"):gmatch("([^\r\n]*)\r?\n") do
    local line = raw:gsub("^%s+", ""):gsub("%s+$", "")
    if line:sub(1, 8):upper() == "#EXTINF:" then
      pending = nz((line:match(",(.+)$") or ""):gsub("^%s+", ""))
    elseif line ~= "" and line:sub(1, 1) ~= "#" then
      local full = resolve_pl_entry(base, line)
      if AUDIO_EXT[ext_of(full)] then
        local t = track_for(full)
        if not t.title and pending and not t.tagged then
          local ar, ti = pending:match("^(.-)%s+%-%s+(.+)$")
          t.pl_title = ti or pending
          t.pl_artist = ar
        end
        pl.tracks[#pl.tracks + 1] = t
      end
      pending = nil
    end
  end
  return pl.tracks
end

-- ---- pictures (decoded art, by source and size) ---------------------------------------------

local pics, pic_n, pic_q, pic_busy = {}, 0, {}, false
local frame_no = 0
local PIC_MAX = 72
local view, redraw          -- forward

local function evict()
  if pic_n <= PIC_MAX then return end
  local list = {}
  for k, e in pairs(pics) do
    if not e.loading and e.used < frame_no then list[#list + 1] = { k, e.used } end
  end
  table.sort(list, function(a, b) return a[2] < b[2] end)
  for i = 1, min(#list, pic_n - PIC_MAX) do
    local e = pics[list[i][1]]
    if e.pic then e.pic:close() end
    pics[list[i][1]] = nil
    pic_n = pic_n - 1
  end
end

local function pump()
  if pic_busy or #pic_q == 0 then return end
  pic_busy = true
  timer.after(0, function()
    local job = table.remove(pic_q, 1)
    local e = job and pics[job.key]
    if e then
      local ok, pic = pcall(ui.picture, job.src[1], { width = job.size, height = job.size, crop = true,
                                                     offset = job.src[2], length = job.src[3] })
      e.loading = nil
      e.pic = ok and pic or nil
      e.failed = not e.pic
    end
    pic_busy = false
    evict()
    if #pic_q == 0 or (job and job.prio) then redraw() end
    if #pic_q > 0 then
      if #pic_q % 4 == 0 then redraw() end
      pump()
    end
  end)
end

-- The picture for src at size (square, cropped), or nil while it loads (or failed).
local function get_pic(src, size, prio)
  if not src then return nil end
  size = floor(size)
  local key = src[1] .. "#" .. (src[2] or 0) .. "@" .. size
  local e = pics[key]
  if e then
    e.used = frame_no
    return e.pic
  end
  pics[key] = { used = frame_no, loading = true }
  pic_n = pic_n + 1
  local job = { key = key, src = src, size = size, prio = prio }
  if prio then table.insert(pic_q, 1, job) else pic_q[#pic_q + 1] = job end
  pump()
  return nil
end

-- ---- generated covers (no art) ---------------------------------------------------------------

local HUES = { "#ff6b8b", "#ffb547", "#7ee081", "#4cc2ff", "#b68cff", "#5ce1e6", "#ff9f5a", "#ffd166" }
local covers, cover_n = {}, 0

local function hash(str)
  local h = 5381
  for i = 1, #str do h = (h * 33 + str:byte(i)) % 2147483647 end
  return h
end

local function gen_cover(c, name, size)
  size = floor(size)
  local key = name .. "@" .. size
  if covers[key] then return covers[key] end
  local h = hash(name)
  local a, b = HUES[h % #HUES + 1], HUES[(h // 8) % #HUES + 1]
  if a == b then b = HUES[(h % #HUES + 3) % #HUES + 1] end
  local function f(shift, lo, hi) return lo + (hi - lo) * ((h >> shift) & 15) / 15 end
  local r = max(6, size // 18)
  local rec = c:record(function(c)
    c:fill_rect(0, 0, size, size, "surface2", r)
    c:alpha(0.55):fill_rect(0, 0, size, size, a, r)
    local dx, dy = f(4, 0.36, 0.64) * size, f(8, 0.36, 0.64) * size
    local dr = min(dx, dy, size - dx, size - dy) - size * 0.03
    c:alpha(0.85):fill_circle(dx, dy, dr, b)
    local rx, ry = f(12, 0.25, 0.75) * size, f(16, 0.25, 0.75) * size
    local rr = min(rx, ry, size - rx, size - ry) * 0.7
    c:alpha(0.7):circle(rx, ry, rr, "#ffffff", max(2, size // 40))
    if size >= 80 then
      for i = 0, 2 do
        local y = size * (0.78 + i * 0.06)
        c:alpha(0.35):line(size * 0.1, y, size * (0.9 - i * 0.18), y, "#ffffff", max(1, size // 100))
      end
    end
    c:alpha(1)
  end)
  cover_n = cover_n + 1
  if cover_n > 80 then covers, cover_n = {}, 1 end
  covers[key] = rec
  return rec
end

-- Art at x, y (size px): the picture if it's decoded, else a generated cover.
local function draw_art(c, src, name, x, y, size, prio)
  size = floor(size)
  local r = max(6, size // 18)
  local pic = get_pic(src, size, prio)
  if pic then c:image(pic, x, y, r) else c:sprite(gen_cover(c, name or "?", size), x, y) end
end

-- An empty cover: a note drawn from primitives (theme colours only).
local function empty_cover(c, x, y, size)
  local r = max(8, size // 18)
  c:fill_rect(x, y, size, size, "surface", r)
  local u = size / 100
  local hx, hy = x + 44 * u, y + 66 * u
  c:fill_circle(hx, hy, 11 * u, "border")
  c:fill_rect(hx + 8 * u, y + 28 * u, max(2, 5 * u), 38 * u, "border")
  c:fill_rect(hx + 8 * u, y + 28 * u, 20 * u, max(2, 5 * u), "border")
end

-- ---- playback state & queue --------------------------------------------------------------------

local stream, cur_t
local pos, dur, state, ducked = 0, 0, nil, false
local play_err
local track_meta = ""
local vol, route = audio.volume(), audio.route()
local mute_saved = 70
local beat = 0

local queue, queue_orig, qpos = {}, {}, 0
local queue_name = ""
local shuffle = kv.get("shuffle", false)
local rep_modes = { "off", "all", "one" }
local rep_mode = kv.get("repeat", "off")
local sleep_min, sleep_ends = 0, 0

local function shuffled(list, first)
  local out = {}
  for _, t in ipairs(list) do if t ~= first then out[#out + 1] = t end end
  for i = #out, 2, -1 do
    local j = math.random(1, i)
    out[i], out[j] = out[j], out[i]
  end
  if first then table.insert(out, 1, first) end
  return out
end

local function save_queue()
  local lines = { tostring(qpos), queue_name, shuffle and "1" or "0" }
  for _, t in ipairs(queue) do lines[#lines + 1] = t.path end
  lines[#lines + 1] = "--orig"
  for _, t in ipairs(queue_orig) do lines[#lines + 1] = t.path end
  pcall(fs.write, QUEUE_FILE, table.concat(lines, "\n") .. "\n")
end

local function load_queue()
  local ok, txt = pcall(fs.read, QUEUE_FILE)
  if not ok or not txt then return end
  local lines = {}
  for l in txt:gmatch("[^\n]+") do lines[#lines + 1] = l end
  if #lines < 3 then return end
  local q, o, into = {}, {}, nil
  into = q
  for i = 4, #lines do
    if lines[i] == "--orig" then into = o
    else into[#into + 1] = track_for(lines[i]) end
  end
  if #q == 0 then return end
  queue, queue_orig = q, (#o > 0 and o or q)
  qpos = max(1, min(#q, tonumber(lines[1]) or 1))
  queue_name = lines[2] or ""
end

-- ---- views (what the list shows) -------------------------------------------------------------

local TABS = { "songs", "albums", "artists", "playlists", "queue" }
local TAB_LABEL = { songs = "Songs", albums = "Albums", artists = "Artists", playlists = "Playlists", queue = "Queue" }
local TAB_SHORT = { songs = "Songs", albums = "Albums", artists = "Artists", playlists = "Lists", queue = "Queue" }
local tab = kv.get("tab", "albums")
if not TAB_LABEL[tab] then tab = "albums" end
local stack = {}          -- drill-downs: { kind = "album"|"artist"|"artist_songs"|"playlist", ref, sel }
local rows = {}           -- the list's rows: { kind, ref, label }
local filter_q = ""
local list_w, list_a, list_b, field_a, field_b
local compact
local pinned_now = false  -- the canvas shows Now playing even while browsing

local function top() return stack[#stack] end

local function track_row_label(t, numbered, show_album)
  local title = nz(t.title) or t.pl_title or strip_ext(t.name)
  local lead = (cur_t == t and stream) and (PLAY .. "  ") or ""
  if numbered and t.num then lead = lead .. t.num .. ".  " end
  local rhs = nz(t.artist) or t.pl_artist or ""
  if show_album and t.album_ref and t.album_ref.name ~= "Unknown album" then
    rhs = rhs ~= "" and (rhs .. " · " .. t.album_ref.name) or t.album_ref.name
  end
  return lead .. title .. "\t" .. rhs
end

local function context_tracks(e)
  if e.kind == "album" then return e.ref.tracks
  elseif e.kind == "artist" or e.kind == "artist_songs" then return e.ref.tracks
  elseif e.kind == "playlist" then return load_playlist(e.ref) end
  return {}
end

local function context_name(e)
  if e.kind == "album" then return e.ref.name
  elseif e.kind == "artist" or e.kind == "artist_songs" then return e.ref.name
  elseif e.kind == "playlist" then return e.ref.name end
  return ""
end

local update_status       -- forward

local function build_rows()
  local q = filter_q:lower()
  local function match(...)
    if q == "" then return true end
    for i = 1, select("#", ...) do
      local v = select(i, ...)
      if v and v:lower():find(q, 1, true) then return true end
    end
    return false
  end
  local out = {}
  local function add(kind, ref, label) out[#out + 1] = { kind = kind, ref = ref, label = label } end
  local e = top()
  if e then
    local parent = #stack > 1 and context_name(stack[#stack - 1]) or TAB_LABEL[tab]
    add("back", nil, BACK .. "  " .. parent .. "\t")
    local list = context_tracks(e)
    if e.kind == "artist" then
      add("play", e, PLAY .. "  Play all\t" .. plural(#list, "song"))
      add("shuffle", e, SHUF .. "  Shuffle\t")
      for _, a in ipairs(e.ref.albums) do
        if match(a.name, a.year) then add("album", a, a.name .. "\t" .. (a.year and (a.year .. " · ") or "") .. plural(#a.tracks, "song")) end
      end
      add("artist_songs", e.ref, "All songs\t" .. plural(#list, "song"))
    else
      if #list > 0 then
        add("play", e, PLAY .. "  Play\t" .. plural(#list, "song"))
        add("shuffle", e, SHUF .. "  Shuffle\t")
      end
      for i, t in ipairs(list) do
        if match(t.title, t.artist, t.name, t.pl_title) then
          out[#out + 1] = { kind = "track", ref = t, ctx = e, idx = i,
                            label = track_row_label(t, e.kind == "album", e.kind ~= "album") }
        end
      end
    end
  elseif tab == "songs" then
    local list = songs
    for i, t in ipairs(list) do
      if match(t.title, t.artist, t.album, t.name) then
        out[#out + 1] = { kind = "track", ref = t, ctx = { kind = "songs", list = list }, idx = i,
                          label = track_row_label(t, false, true) }
      end
    end
  elseif tab == "albums" then
    for _, a in ipairs(albums) do
      if match(a.name, a.artist, a.year) then add("album", a, a.name .. "\t" .. (a.artist or "")) end
    end
  elseif tab == "artists" then
    for _, ar in ipairs(artists) do
      if match(ar.name) then
        add("artist", ar, ar.name .. "\t" .. (#ar.albums > 1 and (plural(#ar.albums, "album") .. " · ") or "")
            .. plural(#ar.tracks, "song"))
      end
    end
  elseif tab == "playlists" then
    for _, pl in ipairs(playlists) do
      if match(pl.name) then add("playlist", pl, pl.name .. "\t" .. (pl.tracks and plural(#pl.tracks, "song") or "")) end
    end
  elseif tab == "queue" then
    for i, t in ipairs(queue) do
      if match(t.title, t.artist, t.name) then
        local lbl = track_row_label(t, false, false)
        if i == qpos and not stream then lbl = "•  " .. lbl end
        out[#out + 1] = { kind = "qtrack", ref = t, idx = i, label = lbl }
      end
    end
  end
  rows = out
  local items = {}
  for i, r in ipairs(out) do items[i] = r.label end
  s.rows = items
  update_status()
end

-- The filter's hint names what is listed (the tabs stay short to fit).
local function sync_tabs()
  local e = stack[#stack]
  local what = e and context_name(e) or TAB_LABEL[tab]:lower()
  local hint = "Filter " .. what .. " (Ctrl+F)"
  for _, f in ipairs({ field_a, field_b }) do
    if f and f._hint ~= hint then f._hint = hint; f:set_placeholder(hint) end
  end
end

-- Rebuild the list keeping the selection on the same thing.
local function refresh_rows(keep)
  local sel = list_w and list_w:selected()
  local was = sel and rows[sel]
  build_rows()
  sync_tabs()
  if not list_w then return end
  local idx
  if keep ~= false and was then
    for i, r in ipairs(rows) do
      if r.ref == was.ref and r.kind == was.kind then idx = i; break end
    end
  end
  if not idx and type(keep) == "number" then idx = keep end
  if idx and rows[idx] then list_w:select(idx) end
end

update_status = function()
  if scanning and not scanned then s.status = "Scanning the library…"; return end
  local e = top()
  local where
  if e then
    local n = #context_tracks(e)
    where = context_name(e) .. " · " .. plural(n, "song")
  elseif tab == "songs" then where = plural(#tracks, "song")
  elseif tab == "albums" then where = plural(#albums, "album")
  elseif tab == "artists" then where = plural(#artists, "artist")
  elseif tab == "playlists" then where = plural(#playlists, "playlist")
  else where = #queue > 0 and (plural(#queue, "song") .. " queued" .. (queue_name ~= "" and (" from " .. queue_name) or ""))
               or "The queue is empty" end
  if filter_q ~= "" then where = where .. " · filter \"" .. filter_q .. "\"" end
  if tag_left > 0 then where = where .. " · reading tags (" .. tag_left .. " left)" end
  s.status = where
end

-- ---- playback ------------------------------------------------------------------------------------

local function poll()
  vol, route = audio.volume(), audio.route()
  if stream then
    state, ducked = stream:state()
    pos, dur = stream:position(), stream:duration() or 0
  else
    state, ducked, pos = nil, false, 0
  end
end

local function animate()
  if not view or view:animating() then return end
  view:animate(function(c, dt)
    if not stream then return false end
    poll()
    if state ~= "playing" then return false end
    beat = beat + dt * 3
  end)
end

local function refresh()
  poll()
  redraw()
  if state == "playing" then animate() end
end

local function stop()
  if stream then stream:close() end
  stream, play_err, dur = nil, nil, 0
  refresh_rows()
  refresh()
end

local play_at, activate, row_tracks      -- forward

local function on_event(what)
  if what == "ended" then
    if rep_mode == "one" then play_at(qpos); return end
    if qpos < #queue then play_at(qpos + 1); return end
    if rep_mode == "all" and #queue > 0 then
      if shuffle then queue = shuffled(queue_orig) end
      play_at(1)
      return
    end
    stream = nil
    refresh_rows()
  elseif what == "error" then
    if stream then stream:close() end
    stream = nil
    play_err = "Read error while playing"
  elseif what == "paused" then
    s.status = "Paused: another app is playing (Space resumes)"
  elseif what == "unducked" then
    update_status()
  end
  refresh()
end

play_at = function(i)
  local t = queue[i]
  if not t then return end
  qpos = i
  read_tags(t)
  -- Open the new stream before closing the old one: a "stopped" event still
  -- queued for a closed stream must not stop the new one (ids are reused).
  local old = stream
  local st, err
  st, err = audio.play(t.path, { category = "media", on_event = function(what)
    if st and st == stream then on_event(what) end
  end })
  if old then old:close() end
  cur_t = t
  if not st then
    stream = nil
    play_err = tostring(err):gsub("^%l", string.upper)
    track_meta = ""
  else
    stream, play_err = st, nil
    local parts = { t.ext:upper() }
    local info = audio.info(t.path)
    if info then parts[#parts + 1] = string.format("%.1f kHz %s", info.rate / 1000, info.channels == 2 and "stereo" or "mono") end
    if t.genre then parts[#parts + 1] = t.genre end
    track_meta = table.concat(parts, " · ")
  end
  kv.set("last", t.path)
  save_queue()
  refresh_rows()
  refresh()
end

-- Start a new queue from list, beginning at start (an index, or nil).
local function play_list(list, start, name, shuffle_it)
  if #list == 0 then return end
  queue_orig = {}
  for i, t in ipairs(list) do queue_orig[i] = t end
  queue_name = name or ""
  if shuffle_it and not shuffle then
    shuffle = true
    kv.set("shuffle", true)
  end
  if shuffle then
    queue = shuffled(queue_orig, start and list[start] or nil)
    start = 1
  else
    queue = {}
    for i, t in ipairs(queue_orig) do queue[i] = t end
  end
  play_at(start or 1)
end

local function toggle()
  if stream then
    local st = stream:state()
    if st == "playing" then stream:pause()
    elseif st == "paused" then stream:resume()
    else play_at(qpos) end
  elseif #queue > 0 then
    play_at(max(1, qpos))
  else
    -- Nothing queued: play what is selected (or everything).
    local i = list_w and list_w:selected()
    local r = i and rows[i]
    if r and r.kind ~= "back" then
      if r.kind == "track" or r.kind == "play" or r.kind == "shuffle" then activate(i)
      else
        local list = row_tracks(r)
        play_list(list, 1, r.ref and r.ref.name)
      end
    elseif #tracks > 0 then play_list(tracks, 1, "Songs") end
  end
  refresh()
end

local function next_track()
  if #queue == 0 then return end
  if qpos < #queue then play_at(qpos + 1)
  elseif rep_mode == "all" then play_at(1) end
end

local function prev_track()
  if #queue == 0 then return end
  if stream and stream:position() > 3000 then stream:seek(0); refresh(); return end
  if qpos > 1 then play_at(qpos - 1)
  elseif rep_mode == "all" then play_at(#queue)
  elseif stream then stream:seek(0); refresh() end
end

local function seek_to(ms)
  if not stream then return end
  stream:seek(max(0, floor(ms)))
  refresh()
end
local function seek(d) if stream then seek_to(stream:position() + d) end end

local function volume(d)
  audio.volume(max(0, min(100, audio.volume() + d)))
  refresh()
end

local function toggle_mute()
  local v = audio.volume()
  if v > 0 then mute_saved = v; audio.volume(0) else audio.volume(mute_saved > 0 and mute_saved or 70) end
  refresh()
end

local function toggle_shuffle()
  shuffle = not shuffle
  kv.set("shuffle", shuffle)
  local cur = queue[qpos]
  if shuffle then
    queue = shuffled(queue_orig, cur)
    qpos = cur and 1 or 0
  else
    queue = {}
    for i, t in ipairs(queue_orig) do
      queue[i] = t
      if t == cur then qpos = i end
    end
  end
  save_queue()
  ui.toast(shuffle and "Shuffle on" or "Shuffle off", 1200)
  refresh_rows()
  redraw()
end

local function cycle_repeat()
  for i, m in ipairs(rep_modes) do
    if m == rep_mode then rep_mode = rep_modes[i % #rep_modes + 1]; break end
  end
  kv.set("repeat", rep_mode)
  ui.toast(rep_mode == "off" and "Repeat off" or rep_mode == "all" and "Repeat all" or "Repeat one", 1200)
  redraw()
end

local function cycle_sleep()
  local opts = { 0, 15, 30, 60 }
  for i, m in ipairs(opts) do
    if m == sleep_min then sleep_min = opts[i % #opts + 1]; break end
  end
  sleep_ends = sleep_min > 0 and (timer.now() + sleep_min * 60000) or 0
  ui.toast(sleep_min > 0 and ("Sleep timer: " .. sleep_min .. " min") or "Sleep timer off", 1400)
  redraw()
end

local function sleep_left() return max(0, (sleep_ends - timer.now()) // 60000 + 1) end

-- The tracks a row stands for (a track, or everything in an album / artist / playlist).
row_tracks = function(r)
  if not r then return {} end
  if r.kind == "track" or r.kind == "qtrack" then return { r.ref } end
  if r.kind == "album" then return r.ref.tracks end
  if r.kind == "artist" or r.kind == "artist_songs" then return r.ref.tracks end
  if r.kind == "playlist" then return load_playlist(r.ref) end
  if r.kind == "play" or r.kind == "shuffle" then return context_tracks(r.ref) end
  return {}
end

local function enqueue(list, next_up)
  if #list == 0 then return end
  if #queue == 0 then
    queue, queue_orig, qpos, queue_name = {}, {}, 1, "Queue"
    for i, t in ipairs(list) do queue[i] = t; queue_orig[i] = t end
    save_queue()
    ui.toast(plural(#list, "song") .. " queued", 1200)
    play_at(1)
    return
  end
  local at = next_up and (qpos + 1) or (#queue + 1)
  for i, t in ipairs(list) do
    table.insert(queue, at + i - 1, t)
    queue_orig[#queue_orig + 1] = t
  end
  save_queue()
  ui.toast((next_up and "Playing next: " or "Added to queue: ") .. plural(#list, "song"), 1200)
  refresh_rows()
end

local function remove_from_queue(i)
  local t = queue[i]
  if not t then return end
  table.remove(queue, i)
  for j, o in ipairs(queue_orig) do if o == t then table.remove(queue_orig, j); break end end
  if i < qpos then qpos = qpos - 1
  elseif i == qpos then
    if stream then stream:close(); stream = nil end
    qpos = min(qpos, #queue)
  end
  if #queue == 0 then qpos, queue_name = 0, "" end
  save_queue()
  refresh_rows(i)
  refresh()
end

-- ---- navigation ------------------------------------------------------------------------------

local function set_filter(q)
  filter_q = q or ""
  if field_a:text() ~= filter_q then field_a:set_text(filter_q) end
  if field_b:text() ~= filter_q then field_b:set_text(filter_q) end
end

local function push(kind, ref)
  local sel = list_w and list_w:selected() or 1
  if #stack > 0 then stack[#stack].sel = sel else stack.root_sel = sel end
  stack[#stack + 1] = { kind = kind, ref = ref }
  pinned_now = false
  set_filter("")
  build_rows()
  sync_tabs()
  if list_w then list_w:select(min(#rows, 2)) end
  redraw()
end

local function pop()
  if #stack == 0 then return end
  stack[#stack] = nil
  local sel = #stack > 0 and stack[#stack].sel or stack.root_sel
  set_filter("")
  build_rows()
  sync_tabs()
  if list_w and sel and rows[sel] then list_w:select(sel) end
  redraw()
end

local function set_tab(name)
  stack = {}
  tab = name
  kv.set("tab", name)
  pinned_now = false
  set_filter("")
  build_rows()
  sync_tabs()
  if list_w then
    local sel = 1
    if name == "queue" and qpos > 0 then sel = qpos end
    if rows[sel] then list_w:select(sel) end
    if compact ~= "mini" then list_w:focus() end
  end
  redraw()
end

activate = function(i)
  local r = rows[i]
  if not r then return end
  if r.kind == "back" then pop()
  elseif r.kind == "album" or r.kind == "artist" or r.kind == "playlist" or r.kind == "artist_songs" then
    if r.kind == "playlist" then load_playlist(r.ref) end
    push(r.kind, r.ref)
  elseif r.kind == "play" or r.kind == "shuffle" then
    local was = shuffle
    if r.kind == "play" and shuffle then shuffle = false; kv.set("shuffle", false) end
    play_list(context_tracks(r.ref), nil, context_name(r.ref), r.kind == "shuffle")
    if r.kind == "play" and was then ui.toast("Shuffle off", 1000) end
  elseif r.kind == "track" then
    local list = r.ctx.list or context_tracks(r.ctx)
    play_list(list, r.idx, r.ctx.list and "Songs" or context_name(r.ctx))
  elseif r.kind == "qtrack" then
    play_at(r.idx)
  end
end

-- Show the playing track's album in the list.
local function go_to_playing()
  local t = cur_t
  if not t or not t.album_ref then return end
  stack, tab = {}, "albums"
  push("album", t.album_ref)
  for i, r in ipairs(rows) do
    if r.ref == t then list_w:select(i); break end
  end
end

-- ---- drawing ---------------------------------------------------------------------------------

local draw, on_press
do
local hits, bar_box, vol_box = {}, nil, nil

local function hit(x, y, w, h, fn) hits[#hits + 1] = { x, y, w, h, fn } end

local function chip(c, x, y, label, on, fn)
  local w = ui.text_width(label, "small") + 28
  if on then
    c:fill_rect(x, y, w, 32, "accent", 16)
    c:text(x + w / 2, y + 16, label, "on_accent", "small", "cm")
  else
    c:rect(x, y, w, 32, "border", 1, 16)
    c:text(x + w / 2, y + 16, label, "dim", "small", "cm")
  end
  hit(x - 4, y - 8, w + 8, 48, fn)
  return w
end

-- The mode chips (keys H, L, T). Returns the row's width.
local function chips(c, x, y, maxw)
  local items = {
    { "Shuffle", shuffle, toggle_shuffle },
    { rep_mode == "one" and "Repeat one" or rep_mode == "all" and "Repeat all" or "Repeat", rep_mode ~= "off", cycle_repeat },
    { sleep_ends > 0 and ("Sleep " .. sleep_left() .. " min") or "Sleep", sleep_ends > 0, cycle_sleep },
  }
  local cx = x
  for _, it in ipairs(items) do
    local w = ui.text_width(it[1], "small") + 28
    if cx + w > x + maxw then break end
    cx = cx + chip(c, cx, y, it[1], it[2], it[3]) + 8
  end
  return cx - x
end

local function state_label()
  if play_err then return "Can't play this file", "err" end
  if ducked and state then return "Quieter while an alert plays", "warn" end
  if state == "paused" then return "Paused", "dim" end
  if state == "playing" then
    return queue_name ~= "" and ("Playing from " .. queue_name) or "Now playing", "dim"
  end
  if cur_t then return "Stopped", "dim" end
  return "Ready", "dim"
end

local function draw_bars(c, x, y)
  if state ~= "playing" then return end
  for i = 1, 4 do
    local v = 0.35 + 0.65 * math.abs(sin(beat * (1.7 + i * 0.6) + i * 1.3))
    local bh = 16 * v
    c:fill_rect(x - (5 - i) * 8, y + 16 - bh, 5, bh, "accent", 2)
  end
end

local function draw_progress(c, x, y, w)
  local frac = dur > 0 and min(1, pos / dur) or 0
  bar_box = { x, y - 18, w, 44 }
  c:fill_rect(x, y, w, 8, "surface2", 4)
  if frac > 0 then c:fill_rect(x, y, max(8, w * frac), 8, "accent", 4) end
  if stream then c:fill_circle(x + w * frac, y + 4, 10, "text") end
  c:text(x, y + 20, stream and mmss(pos) or "0:00", "dim", "small")
  c:text(x + w, y + 20, (stream and dur > 0) and ("-" .. mmss(dur - pos)) or "", "dim", "small", "rt")
end

local function draw_volume(c, x, y, w)
  c:text(x, y, vol == 0 and "Muted" or "Volume", "dim", "small", "lm")
  local vx, vw = x + 84, max(60, min(w - 84 - 56, 260))
  vol_box = { vx, y - 22, vw, 44 }
  c:fill_rect(vx, y - 4, vw, 8, "surface2", 4)
  if vol > 0 then c:fill_rect(vx, y - 4, max(8, vw * vol / 100), 8, "text", 4) end
  c:text(vx + vw + 12, y, vol .. "%", "dim", "small", "lm")
end

local function icon(c, kind, cx, cy, col, k)
  k = k or 1
  if kind == "play" then c:tri(cx - 7 * k, cy - 12 * k, cx - 7 * k, cy + 12 * k, cx + 13 * k, cy, col)
  elseif kind == "pause" then
    c:fill_rect(cx - 9 * k, cy - 11 * k, 6 * k, 22 * k, col, 1)
    c:fill_rect(cx + 3 * k, cy - 11 * k, 6 * k, 22 * k, col, 1)
  elseif kind == "next" then
    c:tri(cx - 9 * k, cy - 10 * k, cx - 9 * k, cy + 10 * k, cx + 5 * k, cy, col)
    c:fill_rect(cx + 5 * k, cy - 10 * k, 4 * k, 20 * k, col)
  elseif kind == "prev" then
    c:tri(cx + 9 * k, cy - 10 * k, cx + 9 * k, cy + 10 * k, cx - 5 * k, cy, col)
    c:fill_rect(cx - 9 * k, cy - 10 * k, 4 * k, 20 * k, col)
  end
end

-- Prev, play/pause, next as round touch targets (keys [ Space ]).
local function transport(c, cx, cy, small)
  local big_r, r, gap, k = 28, 23, 76, 1
  if small then big_r, r, gap, k = 24, 20, 58, 0.85 end
  local function btn(x, kind, big, fn)
    if big then c:fill_circle(x, cy, big_r, "accent"); icon(c, kind, x, cy, "on_accent", k)
    else c:fill_circle(x, cy, r, "surface2"); icon(c, kind, x, cy, "text", k) end
    hit(x - gap / 2, cy - 30, gap, 60, fn)
  end
  btn(cx - gap, "prev", false, prev_track)
  btn(cx, state == "playing" and "pause" or "play", true, toggle)
  btn(cx + gap, "next", false, next_track)
end

local function now_title() return cur_t and display_title(cur_t) or "Nothing playing" end
local function now_sub()
  if not cur_t then return "" end
  local parts = {}
  if cur_t.artist then parts[#parts + 1] = cur_t.artist end
  if cur_t.album_ref and cur_t.album_ref.name ~= "Unknown album" then parts[#parts + 1] = cur_t.album_ref.name
  elseif cur_t.album then parts[#parts + 1] = cur_t.album end
  if cur_t.year then parts[#parts + 1] = cur_t.year end
  return table.concat(parts, " · ")
end

local function draw_empty(c, w, h)
  local cx, cy = w / 2, h / 2
  local size = floor(min(120, h * 0.3, w * 0.4))
  empty_cover(c, cx - size / 2, cy - size - 12, size)
  if scanning and not scanned then
    c:text(cx, cy + 22, "Scanning the library…", "dim", "body", "cm")
    return
  end
  c:text(cx, cy + 20, "No music yet", "text", "title", "cm")
  local lines = w < 560 and { "Copy .flac, .mp3 or .wav files", "to sd:/music or home:/music,", "then press Ctrl+R to rescan" }
                or { "Copy .flac, .mp3 or .wav files (or .m3u8 playlists) to", "sd:/music or home:/music, then press Ctrl+R to rescan" }
  for i, l in ipairs(lines) do c:text(cx, cy + 32 + 24 * i, l, "dim", "small", "cm") end
end

-- Up next: small covers of the following queue entries (tap to jump).
local function draw_up_next(c, x, y, w)
  local n = #queue - qpos
  if n <= 0 then return end
  c:text(x, y, "Up next", "dim", "small")
  local size, gap = 64, 14
  local cell = size + 150
  local cols = max(1, floor((w + gap) / (cell + gap)))
  for i = 1, min(n, cols) do
    local t = queue[qpos + i]
    local cx = x + (i - 1) * (cell + gap)
    draw_art(c, art_of_track(t), display_title(t), cx, y + 26, size)
    c:text(cx + size + 10, y + 34, fit(display_title(t), 140, "small"), "text", "small")
    c:text(cx + size + 10, y + 60, fit(display_artist(t), 140, "small"), "dim", "small")
    local qi = qpos + i
    hit(cx, y + 20, cell, size + 12, function() play_at(qi) end)
  end
end

-- The big now-playing view (wide windows): the cover, and beside it a
-- column of details, chips, progress, transport and volume (top-down).
local function draw_now(c, w, h)
  local lbl, lcol = state_label()
  local up_h = (#queue - qpos > 0 and h >= 560) and 110 or 0
  local avail = h - up_h
  local COL_H = 344
  local size = floor(min(avail - 40, w * 0.42, 360))
  local ax = 20
  local tx = ax + size + 32
  local tw = w - tx - 20
  local block = max(size, min(COL_H, avail - 32))
  local top_y = max(16, floor((avail - block) / 2))
  local ay = top_y + floor((block - size) / 2)
  if cur_t then
    draw_art(c, art_of_track(cur_t), now_title(), ax, ay, size, true)
    hit(ax, ay, size, size, go_to_playing)
  else
    empty_cover(c, ax, ay, size)
  end
  local y = top_y + max(0, floor((block - COL_H) / 2))
  c:text(tx, y, fit(lbl, tw - 50, "small"), lcol, "small")
  draw_bars(c, tx + tw, y)
  c:text(tx, y + 26, fit(now_title(), tw, "title"), cur_t and "text" or "dim", "title")
  local ny = y + 64
  local sub = now_sub()
  if sub ~= "" then
    c:text(tx, ny, fit(sub, tw, "body"), "text", "body")
    ny = ny + 32
  end
  local meta = play_err or (stream and ((route == "headphones" and "Headphones" or "Speaker") ..
               (track_meta ~= "" and (" · " .. track_meta) or "")))
               or (cur_t and "Space plays" or "Pick an album, artist or song and press Enter")
  c:text(tx, ny, fit(meta, tw, "small"), play_err and "err" or "dim", "small")
  chips(c, tx, ny + 34, tw)
  local py = ny + 100
  draw_progress(c, tx, py, tw)
  local ty = py + 82
  transport(c, tx + min(tw, 360) / 2, ty)
  if ty + 66 <= avail then draw_volume(c, tx, ty + 62, tw) end
  if up_h > 0 then draw_up_next(c, 20, h - up_h + 6, w - 40) end
end

-- A mini player along the bottom of the browse views (tap the cover or title for Now playing).
local MINI_H = 84
local function draw_mini_bar(c, w, h)
  local y = h - MINI_H
  c:fill_rect(0, y, w, MINI_H, "surface")
  local frac = dur > 0 and min(1, pos / dur) or 0
  bar_box = { 0, y - 10, w, 20 }
  c:fill_rect(0, y, w, 4, "surface2")
  if frac > 0 then c:fill_rect(0, y, w * frac, 4, "accent") end
  local size = 60
  draw_art(c, art_of_track(cur_t), now_title(), 14, y + 14, size, true)
  local tx = 14 + size + 14
  local tw = w - tx - 230
  local lbl = state_label()
  c:text(tx, y + 16, fit(now_title(), tw, "body"), "text", "body")
  local sub = play_err or now_sub()
  c:text(tx, y + 48, fit(sub ~= "" and sub or lbl, tw, "small"), play_err and "err" or "dim", "small")
  hit(0, y + 8, tx + tw, MINI_H - 8, function() pinned_now = true; redraw() end)
  transport(c, w - 110, y + MINI_H / 2 + 2, true)
end

-- Header for album / artist / playlist previews: art, kind, name, details, Play / Shuffle.
local function draw_header(c, w, kind, name, line2, line3, art_fn, list, ctx_name)
  local size = floor(min(w * 0.38, 240))
  local ax, ay = 20, 20
  art_fn(ax, ay, size)
  local tx = ax + size + 28
  local tw = w - tx - 20
  c:text(tx, ay + 4, kind, "dim", "small")
  c:text(tx, ay + 30, fit(name, tw, "title"), "text", "title")
  local y = ay + 68
  if line2 and line2 ~= "" then c:text(tx, y, fit(line2, tw, "body"), "text", "body"); y = y + 30 end
  if line3 and line3 ~= "" then c:text(tx, y, fit(line3, tw, "small"), "dim", "small"); y = y + 28 end
  if #list > 0 then
    local by = max(y + 12, ay + size - 40)
    local pw = chip(c, tx, by, "Play", true, function()
      if shuffle then shuffle = false; kv.set("shuffle", false) end
      play_list(list, 1, ctx_name)
    end)
    chip(c, tx + pw + 10, by, "Shuffle", false, function() play_list(list, nil, ctx_name, true) end)
  end
  return ay + size + 24
end

-- Track lines under a header (tap to play from there).
local function draw_track_lines(c, x, y, w, bottom, list, numbered, ctx_name)
  local lh = 40
  local n = floor((bottom - y) / lh)
  if n <= 0 then return end
  local shown = min(#list, n)
  if #list > n then shown = n - 1 end
  for i = 1, shown do
    local t = list[i]
    local ly = y + (i - 1) * lh
    local playing = cur_t == t and stream
    if playing then c:fill_rect(x - 8, ly, w + 16, lh - 4, "surface", 8) end
    local num = numbered and (t.num and tostring(t.num) or "·") or tostring(i)
    c:text(x + 24, ly + 18, num, playing and "accent" or "dim", "small", "rm")
    c:text(x + 40, ly + 18, fit(nz(t.title) or t.pl_title or strip_ext(t.name), w - 200, "body"),
           playing and "accent" or "text", "body", "lm")
    local rhs = numbered and "" or (nz(t.artist) or t.pl_artist or "")
    if rhs ~= "" then c:text(x + w, ly + 18, fit(rhs, 150, "small"), "dim", "small", "rm") end
    hit(x - 8, ly, w + 16, lh - 4, function() play_list(list, i, ctx_name) end)
  end
  if #list > shown then
    c:text(x + 40, y + shown * lh + 18, "+" .. (#list - shown) .. " more in the list", "dim", "small", "lm")
  end
end

local function draw_album(c, w, h, a)
  local bottom = h - (cur_t and MINI_H or 0) - 10
  local n = #a.tracks
  local line3 = {}
  if a.year then line3[#line3 + 1] = a.year end
  line3[#line3 + 1] = plural(n, "song")
  if a.genre then line3[#line3 + 1] = a.genre end
  local y = draw_header(c, w, "ALBUM", a.name, a.artist, table.concat(line3, " · "), function(x, y, size)
    draw_art(c, art_of_album(a), a.name, x, y, size, true)
  end, a.tracks, a.name)
  draw_track_lines(c, 28, y, w - 56, bottom, a.tracks, true, a.name)
end

local function draw_artist(c, w, h, ar)
  local bottom = h - (cur_t and MINI_H or 0) - 10
  local first = ar.albums[1]
  local y = draw_header(c, w, "ARTIST", ar.name, plural(#ar.albums, "album") .. " · " .. plural(#ar.tracks, "song"),
    nil, function(x, y, size)
      draw_art(c, first and art_of_album(first), ar.name, x, y, size, true)
    end, ar.tracks, ar.name)
  -- The albums as a grid of covers (tap to open).
  local cell = 150
  local cols = max(1, floor((w - 40 + 20) / (cell + 20)))
  local rows_fit = floor((bottom - y) / (cell + 60))
  local slots = cols * max(0, rows_fit)
  for i, a in ipairs(ar.albums) do
    if i > slots then break end
    local cx = 20 + ((i - 1) % cols) * (cell + 20)
    local cy = y + ((i - 1) // cols) * (cell + 60)
    if i == slots and #ar.albums > slots then
      c:fill_rect(cx, cy, cell, cell, "surface", 10)
      c:text(cx + cell / 2, cy + cell / 2, "+" .. (#ar.albums - slots + 1), "dim", "title", "cm")
      break
    end
    draw_art(c, art_of_album(a), a.name, cx, cy, cell)
    c:text(cx, cy + cell + 8, fit(a.name, cell, "small"), "text", "small")
    c:text(cx, cy + cell + 32, fit((a.year and (a.year .. " · ") or "") .. plural(#a.tracks, "song"), cell, "small"), "dim", "small")
    hit(cx, cy, cell, cell + 52, function()
      if not (top() and top().kind == "artist" and top().ref == ar) then push("artist", ar) end
      push("album", a)
    end)
  end
end

-- Up to four different covers of a playlist, as a 2 x 2 mosaic.
local function mosaic(c, list, name, x, y, size)
  local srcs, seen = {}, {}
  for _, t in ipairs(list) do
    local a = t.album_ref
    local src = a and art_of_album(a) or art_of_track(t)
    local k = src and (src[1] .. src[2]) or nil
    if src and not seen[k] then seen[k] = true; srcs[#srcs + 1] = src end
    if #srcs == 4 then break end
  end
  if #srcs < 4 then
    draw_art(c, srcs[1], name, x, y, size, true)
    return
  end
  local half = floor(size / 2)
  for i = 1, 4 do
    local px, py = x + ((i - 1) % 2) * half, y + ((i - 1) // 2) * half
    local pic = get_pic(srcs[i], half, true)
    if pic then c:image(pic, px, py, 0) else c:sprite(gen_cover(c, name .. i, half), px, py) end
  end
end

local function draw_playlist(c, w, h, pl)
  local bottom = h - (cur_t and MINI_H or 0) - 10
  local list = load_playlist(pl)
  local y = draw_header(c, w, "PLAYLIST", pl.name, pl.err or plural(#list, "song"), base_of(dir_of(pl.path)),
    function(x, y, size) mosaic(c, list, pl.name, x, y, size) end, list, pl.name)
  draw_track_lines(c, 28, y, w - 56, bottom, list, false, pl.name)
end

-- What the wide canvas previews: the selected album / artist / playlist row,
-- else the drill-down being browsed, else Now playing.
local function browse_target()
  if pinned_now then return nil end
  local r = list_w and rows[list_w:selected() or 0]
  if r then
    if r.kind == "album" or r.kind == "artist" or r.kind == "playlist" then return r.kind, r.ref end
    if r.kind == "artist_songs" then return "artist", r.ref end
  end
  local e = top()
  if e then
    if e.kind == "artist_songs" then return "artist", e.ref end
    return e.kind, e.ref
  end
end

local function draw_compact(c, w, h)
  local lbl, lcol = state_label()
  local pad = 12
  local size = floor(max(40, min(w * 0.24, 92, h - 160)))
  local ax, ay = pad, pad
  if cur_t then draw_art(c, art_of_track(cur_t), now_title(), ax, ay, size, true) else empty_cover(c, ax, ay, size) end
  if cur_t then hit(ax, ay, size, size, go_to_playing) end
  local tx = ax + size + 14
  local tw = w - tx - pad
  c:text(tx, ay, fit(lbl, tw - 44, "small"), lcol, "small")
  draw_bars(c, tx + tw, ay)
  c:text(tx, ay + 22, fit(now_title(), tw, "title"), cur_t and "text" or "dim", "title")
  local sub = play_err or now_sub()
  if sub ~= "" and size >= 70 then
    c:text(tx, ay + 54, fit(sub, tw, "small"), play_err and "err" or "dim", "small")
  end
  local y = ay + size + 20
  if y + 34 <= h then
    draw_progress(c, pad, y, w - 2 * pad)
    y = y + 44
  end
  if y + 56 <= h then
    transport(c, w / 2, y + 28)
    y = y + 64
  end
  if y + 32 <= h then
    local used = chips(c, pad, y, w - 2 * pad)
    if w - 2 * pad - used >= 250 then
      draw_volume(c, pad + used + 16, y + 16, w - 2 * pad - used - 16)
      return
    end
    y = y + 50
  end
  if y + 12 <= h then draw_volume(c, pad, y + 4, w - 2 * pad) end
end

local function draw_mini(c, w, h)
  local lbl = state_label()
  local pad, size = 10, 44
  if cur_t then draw_art(c, art_of_track(cur_t), now_title(), pad, pad, size, true) else empty_cover(c, pad, pad, size) end
  local tx, tw = pad + size + 12, w - 2 * pad - size - 12
  local times = stream and dur > 0 and (mmss(pos) .. " / " .. mmss(dur)) or lbl
  c:text(tx, pad - 2, fit(times, tw - 44, "small"), play_err and "err" or "dim", "small")
  draw_bars(c, tx + tw, pad - 2)
  c:text(tx, pad + 18, fit(now_title(), tw, "title"), cur_t and "text" or "dim", "title")
  local by = pad + size + 12
  local frac = dur > 0 and min(1, pos / dur) or 0
  bar_box = { pad, by - 12, w - 2 * pad, 28 }
  c:fill_rect(pad, by, w - 2 * pad, 6, "surface2", 3)
  if frac > 0 then c:fill_rect(pad, by, max(6, (w - 2 * pad) * frac), 6, "accent", 3) end
  if by + 16 + 56 <= h then transport(c, w / 2, max(by + 44, h - 34)) end
end

draw = function(c, w, h)
  frame_no = frame_no + 1
  c:clear("bg")
  hits, bar_box, vol_box = {}, nil, nil
  if not cur_t and #tracks == 0 and #playlists == 0 then
    draw_empty(c, w, h)
    return
  end
  if compact == "mini" or (compact ~= "wide" and h < 230) then draw_mini(c, w, h); return end
  if compact == "compact" or w < 520 or h < 300 then draw_compact(c, w, h); return end
  local kind, ref = browse_target()
  if not kind then draw_now(c, w, h); return end
  if kind == "album" then draw_album(c, w, h, ref)
  elseif kind == "artist" then draw_artist(c, w, h, ref)
  elseif kind == "playlist" then draw_playlist(c, w, h, ref) end
  if cur_t then draw_mini_bar(c, w, h) end
end

redraw = function() if view then view:redraw() end end

on_press = function(c, x, y)
  local b = bar_box
  if b and stream and dur > 0 and x >= b[1] - 10 and x <= b[1] + b[3] + 10 and y >= b[2] and y <= b[2] + b[4] then
    seek_to(dur * max(0, min(1, (x - b[1]) / b[3])))
    return
  end
  local vb = vol_box
  if vb and x >= vb[1] - 10 and x <= vb[1] + vb[3] + 10 and y >= vb[2] and y <= vb[2] + vb[4] then
    audio.volume(floor(100 * max(0, min(1, (x - vb[1]) / vb[3])) + 0.5))
    refresh()
    return
  end
  for i = #hits, 1, -1 do
    local hb = hits[i]
    if x >= hb[1] and x <= hb[1] + hb[3] and y >= hb[2] and y <= hb[2] + hb[4] then hb[5](); return end
  end
end
end

-- ---- scanning --------------------------------------------------------------------------------

local pending_open
local open_path          -- forward

local function after_index()
  build_index()
  -- Playlist and queue entries made before the scan: swap in library tracks.
  for i, t in ipairs(queue) do queue[i] = by_path[t.path:lower()] or t end
  for i, t in ipairs(queue_orig) do queue_orig[i] = by_path[t.path:lower()] or t end
  if cur_t then cur_t = by_path[cur_t.path:lower()] or cur_t end
  for _, pl in ipairs(playlists) do pl.tracks = nil end
end

-- Two passes after the window is up: list the folders (the library shows at
-- once, with cached tags), then read new files' tags and art a batch at a time.
local function scan()
  if scanning then return end
  scanning, scanned = true, false
  update_status()
  redraw()
  timer.after(0, function()
    tracks, by_path, playlists, dir_art = {}, {}, {}, {}
    local seen, pls = {}, {}
    for _, root in ipairs(ROOTS) do
      if root == "home:/music" and not fs.exists(root) then pcall(fs.mkdir, root) end
      scan_dir(root, 0, seen, pls)
    end
    table.sort(pls, function(a, b) return sort_key(a.name) < sort_key(b.name) end)
    playlists = pls
    local cache = load_cache()
    local todo = {}
    for _, t in ipairs(tracks) do
      local f = cache[t.path]
      if not (f and from_cache(t, f)) then todo[#todo + 1] = t end
    end
    after_index()
    scanned = true
    tag_left = #todo
    refresh_rows()
    if list_w and not list_w:selected() and rows[1] then list_w:select(1) end
    redraw()
    if pending_open then
      local p = pending_open
      pending_open = nil
      open_path(p)
    end
    local i = 0
    local function batch()
      local t0 = timer.now()
      while i < #todo and timer.now() - t0 < 40 do
        i = i + 1
        read_tags(todo[i])
      end
      tag_left = #todo - i
      if i < #todo then
        if i % 50 < 5 then update_status() end
        timer.after(10, batch)
      else
        scanning = false
        if #todo > 0 then
          after_index()
          save_cache()
        end
        refresh_rows()
        redraw()
      end
    end
    batch()
  end)
end

-- ---- window ----------------------------------------------------------------------------------

local function on_filter(_, t)
  if (t or "") == filter_q then return end
  filter_q = t or ""
  local other = list_w == list_a and field_b or field_a
  if other:text() ~= filter_q then other:set_text(filter_q) end
  build_rows()
  if list_w and rows[1] then list_w:select(1) end
  redraw()
end

local function on_select()
  if compact == "wide" then redraw() end
end

local function tab_row(id, hidden)
  local spec = { id = id, hidden = hidden }
  for _, name in ipairs(TABS) do
    spec[#spec + 1] = ui.button{ TAB_SHORT[name], id = id .. "_" .. name, grow = 1,
                                 on_press = function() set_tab(name) end }
  end
  return ui.row(spec)
end

-- The compact list (and its tabs and filter) only when there is something to list.
local function show_list(win)
  local on = compact == "compact" and not (scanned and #tracks == 0 and #playlists == 0)
  win:find("tabs2"):hide(not on)
  field_b:hide(not on)
  list_b:hide(not on)
end

local win
-- Wide (>= 900 px): library | canvas. Compact (a split pane): player on top,
-- tabs + filter + list below. Mini (an overlay corner): just the player.
local function layout(w_, w, h)
  local m = w >= 900 and "wide" or h >= 400 and "compact" or "mini"
  if m == compact then return end
  local sel = list_w and list_w:selected()
  compact = m
  local narrow = m ~= "wide"
  win:find("split").left:hide(narrow)
  show_list(win)
  win:find("status"):hide(m == "mini")
  list_w = narrow and list_b or list_a
  local other = narrow and field_b or field_a
  if other:text() ~= filter_q then other:set_text(filter_q) end
  if sel and rows[sel] then list_w:select(sel) end
  if m ~= "mini" then list_w:focus() end
  redraw()
end

win = ui.window{
  title = "Music",
  on_resize = layout,
  ui.split{ id = "split", ratio = 0.42,
    ui.column{ grow = 1,
      tab_row("tabs"),
      ui.field{ id = "search", placeholder = "Filter (Ctrl+F)", on_change = on_filter,
                on_submit = function() list_w:focus() end },
      ui.list{ items = s.bind.rows, id = "list", focus = true, grow = 1, empty = "Nothing here",
               on_select = on_select, on_activate = function(_, i) activate(i) end },
    },
    ui.column{ grow = 1,
      ui.canvas{ id = "view", grow = 1, on_draw = draw, on_press = on_press },
      tab_row("tabs2", true),
      ui.field{ id = "search2", placeholder = "Filter (Ctrl+F)", hidden = true, on_change = on_filter,
                on_submit = function() list_w:focus() end },
      ui.list{ items = s.bind.rows, id = "list2", grow = 1, hidden = true, empty = "Nothing here",
               on_select = on_select, on_activate = function(_, i) activate(i) end },
      ui.text{ id = "status", s.bind.status, style = "small" },
    },
  },
}
list_a, list_b = win:find("list"), win:find("list2")
field_a, field_b = win:find("search"), win:find("search2")
list_w = list_a
view = win:find("view")

local function sel_row() return list_w and rows[list_w:selected() or 0] end

win:command{ id = "toggle", title = "Play / pause", keys = "Space", fn = toggle }
win:command{ id = "prev", title = "Previous track", keys = "[", fn = prev_track }
win:command{ id = "next", title = "Next track", keys = "]", fn = next_track }
win:command{ id = "stop", title = "Stop", keys = "s", fn = stop }
win:command{ id = "find", title = "Filter the list", keys = "Ctrl+F", fn = function()
  if compact == "mini" then ui.toast("Make the window larger to filter", 1500); return end
  (compact == "compact" and field_b or field_a):focus()
end }
for i, name in ipairs(TABS) do
  win:command{ id = "tab_" .. name, title = "Show " .. TAB_LABEL[name], keys = tostring(i),
               fn = function() set_tab(name) end }
end
win:command{ id = "back", title = "Back", keys = "Bksp", fn = pop }
win:command{ id = "play_next", title = "Play next (the selected song, album, artist or playlist)", keys = "n",
             fn = function() enqueue(row_tracks(sel_row()), true) end }
win:command{ id = "add_queue", title = "Add to queue", keys = "a",
             fn = function() enqueue(row_tracks(sel_row()), false) end }
win:command{ id = "remove_queue", title = "Remove from queue", keys = "x", fn = function()
  local r = sel_row()
  if r and r.kind == "qtrack" then remove_from_queue(r.idx) else ui.toast("Select a song in the Queue tab", 1500) end
end }
win:command{ id = "clear_queue", title = "Clear the queue", fn = function()
  if stream then stream:close(); stream = nil end
  queue, queue_orig, qpos, queue_name, cur_t = {}, {}, 0, "", nil
  save_queue()
  refresh_rows()
  refresh()
end }
win:command{ id = "now", title = "Now playing / browse", keys = "v", fn = function()
  pinned_now = not pinned_now
  redraw()
end }
win:command{ id = "goto", title = "Go to the playing album", keys = "g", fn = go_to_playing }
win:command{ id = "shuffle", title = "Shuffle on / off", keys = "h", fn = toggle_shuffle }
win:command{ id = "repeat", title = "Repeat: off / all / one", keys = "l", fn = cycle_repeat }
win:command{ id = "sleep", title = "Sleep timer: off / 15 / 30 / 60 min", keys = "t", fn = cycle_sleep }
win:command{ id = "mute", title = "Mute / unmute", keys = "m", fn = toggle_mute }
win:command{ id = "rescan", title = "Rescan the library", keys = "Ctrl+R", fn = scan }
win:command{ id = "vol_down", title = "Volume down", keys = "Ctrl+Down", fn = function() volume(-10) end }
win:command{ id = "vol_up", title = "Volume up", keys = "Ctrl+Up", fn = function() volume(10) end }
win:command{ id = "seek_back", title = "Seek back 10 s", keys = "Left", hidden = true, fn = function() seek(-10000) end }
win:command{ id = "seek_fwd", title = "Seek forward 10 s", keys = "Right", hidden = true, fn = function() seek(10000) end }

-- Another app opened a track or playlist here (Files, Recorder: tb.apps.open).
-- A library track plays with its album as the queue; anything else with its
-- folder as the queue, so Next / Prev walk the neighbouring tracks.
open_path = function(path)
  ui.show()
  if not scanned then pending_open = path; return end
  local norm = path:gsub("^sd:/home/music/", "home:/music/")
  local name = base_of(norm)
  local ext = ext_of(name)
  if PL_EXT[ext] then
    local pl
    for _, p in ipairs(playlists) do if p.path:lower() == norm:lower() then pl = p end end
    pl = pl or { path = norm, name = strip_ext(name) }
    local list = load_playlist(pl)
    if #list == 0 then ui.toast("Nothing to play in " .. pl.name, 2000); return end
    stack, tab = {}, "playlists"
    push("playlist", pl)
    play_list(list, 1, pl.name)
    return
  end
  if not AUDIO_EXT[ext] then ui.toast("Music can't play ." .. ext .. " files", 2000); return end
  local t = by_path[norm:lower()]
  if t and t.album_ref then
    stack, tab = {}, "albums"
    push("album", t.album_ref)
    for i, o in ipairs(t.album_ref.tracks) do
      if o == t then play_list(t.album_ref.tracks, i, t.album_ref.name); return end
    end
  end
  local dir = dir_of(norm)
  local list = {}
  local ok, entries = pcall(fs.list, dir)
  for _, e in ipairs(ok and entries or {}) do
    if not e.dir and AUDIO_EXT[ext_of(e.name)] then list[#list + 1] = track_for(dir .. "/" .. e.name) end
  end
  if #list == 0 then list[1] = track_for(norm) end
  table.sort(list, function(a, b) return sort_key(a.name) < sort_key(b.name) end)
  for i, o in ipairs(list) do
    if o.path == norm then play_list(list, i, base_of(dir)); return end
  end
  play_list(list, 1, base_of(dir))
end

function on_command(id, arg)
  if id == "open" and arg then open_path(arg)
  elseif id == "rescan" then scan()
  elseif id == "toggle" then toggle() end
end

function on_suspend() save_queue() end

load_queue()
if queue[qpos] then cur_t = queue[qpos] end
poll()
scan()
timer.every(1000, function()
  if sleep_ends > 0 and timer.now() >= sleep_ends then
    sleep_ends, sleep_min = 0, 0
    if stream then stream:pause() end
    ui.toast("Sleep timer: playback paused", 2000)
    refresh()
    return
  end
  local v, r = audio.volume(), audio.route()
  if v ~= vol or r ~= route or sleep_ends > 0 or (stream and state ~= "playing") then refresh() end
end)
