-- Music (v3.1): a FLAC / MP3 / WAV library player drawn on one canvas.
--
--  * Sidebar sections (Ctrl+1-5): Albums and Artists as cover grids, Songs as
--    rows with thumbnails, Playlists (M3U8 / M3U / M4U) as mosaics, and the
--    play Queue. Albums, artists and playlists open to a page with big art and
--    Play / Shuffle / Queue buttons.
--  * Touch: tap, drag to scroll (with fling). Keyboard: arrows move the
--    selection, Enter opens or plays, Esc / Bksp go back, typing searches the
--    current page, Space plays / pauses; Ctrl shortcuts for the rest.
--  * Album art: embedded pictures (ID3v2 APIC / PIC, FLAC PICTURE) or a
--    cover.jpg / folder.jpg / front.jpg next to the tracks (ui.picture +
--    c:image, API level 4). Tracks without art get a generated cover.
--  * A player bar along the bottom and a full Now playing view; queue with
--    Play next (Ctrl+N), Add to queue (Ctrl+E), shuffle, repeat, sleep timer.
--  * Tags and art locations are cached in data:/library.v3; the queue
--    survives restarts.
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

local frame_no = 0
local view, redraw          -- forward
local get_pic
do
local pics, pic_n, pic_q, pic_busy = {}, 0, {}, false
local PIC_MAX = 96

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
    -- Skip jobs for art that has scrolled away since (it is asked for again if it comes back).
    local job = table.remove(pic_q, 1)
    while job and not job.prio and pics[job.key] and pics[job.key].used < frame_no - 1 do
      pics[job.key] = nil
      pic_n = pic_n - 1
      job = table.remove(pic_q, 1)
    end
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
get_pic = function(src, size, prio)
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
end

-- ---- generated covers (no art) ---------------------------------------------------------------

local HUES = { "#ff6b8b", "#ffb547", "#7ee081", "#4cc2ff", "#b68cff", "#5ce1e6", "#ff9f5a", "#ffd166" }

local function hash(str)
  local h = 5381
  for i = 1, #str do h = (h * 33 + str:byte(i)) % 2147483647 end
  return h
end

local gen_cover
do
local covers, cover_n = {}, 0
gen_cover = function(c, name, size)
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
end

-- Art at x, y (size px): the picture if it's decoded, else a generated cover.
local function draw_art(c, src, name, x, y, size, prio, radius)
  size = floor(size)
  local r = radius or max(6, size // 18)
  local pic = get_pic(src, size, prio)
  if pic then c:image(pic, x, y, r) else c:sprite(gen_cover(c, name or "?", size), x, y) end
end

-- A round artist picture: their first album's art, else their initial on a colour.
local function draw_avatar(c, src, name, x, y, size, prio)
  size = floor(size)
  local pic = get_pic(src, size, prio)
  if pic then c:image(pic, x, y, size // 2); return end
  local h = hash(name or "?")
  c:fill_circle(x + size / 2, y + size / 2, size / 2, HUES[h % #HUES + 1])
  local initial = (name or "?"):match("^[%z\1-\127\194-\244][\128-\191]*") or "?"
  c:text(x + size / 2, y + size / 2, initial:upper(), "#ffffff", "title", "cm")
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


-- ---- playback ------------------------------------------------------------------------------------

local qver = 0                  -- bumps when the queue or the playing track changes
local anim_tick                 -- forward: starts the canvas animation (fling)
local activate_selected         -- forward: Space with nothing queued plays the selection

local function poll()
  vol, route = audio.volume(), audio.route()
  if stream then
    state, ducked = stream:state()
    pos, dur = stream:position(), stream:duration() or 0
  else
    state, ducked, pos = nil, false, 0
  end
end

local function refresh()
  poll()
  redraw()
end

local function changed() qver = qver + 1 end

local function stop()
  if stream then stream:close() end
  stream, play_err, dur = nil, nil, 0
  changed()
  refresh()
end

local play_at        -- forward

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
    changed()
  elseif what == "error" then
    if stream then stream:close() end
    stream = nil
    play_err = "Read error while playing"
  elseif what == "paused" then
    ui.toast("Paused: another app is playing", 2000)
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
    if info then parts[#parts + 1] = string.format("%.1f kHz", info.rate / 1000) end
    track_meta = table.concat(parts, " · ")
  end
  kv.set("last", t.path)
  save_queue()
  changed()
  refresh()
end

-- Start a new queue from list, beginning at start (an index, or nil).
local function play_list(list, start, name, shuffle_it)
  if #list == 0 then return end
  queue_orig = {}
  for i, t in ipairs(list) do queue_orig[i] = t end
  queue_name = name or ""
  if shuffle_it ~= nil then
    shuffle = shuffle_it and true or false
    kv.set("shuffle", shuffle)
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
  elseif not activate_selected() and #songs > 0 then
    play_list(songs, 1, "Songs")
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
  changed()
  ui.toast(shuffle and "Shuffle on" or "Shuffle off", 1000)
  redraw()
end

local function cycle_repeat()
  for i, m in ipairs(rep_modes) do
    if m == rep_mode then rep_mode = rep_modes[i % #rep_modes + 1]; break end
  end
  kv.set("repeat", rep_mode)
  ui.toast(rep_mode == "off" and "Repeat off" or rep_mode == "all" and "Repeat all" or "Repeat one", 1000)
  redraw()
end

local function cycle_sleep()
  local opts = { 0, 15, 30, 60 }
  for i, m in ipairs(opts) do
    if m == sleep_min then sleep_min = opts[i % #opts + 1]; break end
  end
  sleep_ends = sleep_min > 0 and (timer.now() + sleep_min * 60000) or 0
  ui.toast(sleep_min > 0 and ("Sleep timer: " .. sleep_min .. " min") or "Sleep timer off", 1200)
  redraw()
end

local function sleep_left() return max(0, (sleep_ends - timer.now()) // 60000 + 1) end

local function enqueue(list, next_up)
  if #list == 0 then return end
  if #queue == 0 then
    queue, queue_orig, qpos, queue_name = {}, {}, 1, "Queue"
    for i, t in ipairs(list) do queue[i] = t; queue_orig[i] = t end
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
  changed()
  ui.toast((next_up and "Playing next: " or "Added to queue: ") .. plural(#list, "song"), 1200)
  redraw()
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
    cur_t = queue[qpos]
  end
  if #queue == 0 then qpos, queue_name, cur_t = 0, "", nil end
  save_queue()
  changed()
  refresh()
end

-- ---- layout state ------------------------------------------------------------------------------
--
-- The OS layout: a left sidebar (sections with their keys, and the player),
-- a dense list pane, and a detail pane for the selected album / artist /
-- playlist (or Now playing). Left / Right move the focus between panes; the
-- focused item always shows the accent. In a narrow pane the sidebar is an
-- icon rail and the detail replaces the list until Esc.

local SECTIONS = { "albums", "artists", "songs", "playlists", "queue" }
local SEC_LABEL = { albums = "Albums", artists = "Artists", songs = "Songs", playlists = "Playlists", queue = "Queue" }
local SEC_ICON = { albums = "\u{F03E}", songs = "\u{F001}", playlists = "\u{F00B}", queue = "\u{F0C9}" }
local section = kv.get("section", "albums")
if not SEC_LABEL[section] then section = "albums" end
local lists = {}
for _, n in ipairs(SECTIONS) do lists[n] = { scroll = 0, sel = 1 } end
local query = ""                -- filters the list pane (typed)
local focus = "list"            -- "nav" | "list" | "detail"
local pinned_now = false        -- the detail shows Now playing whatever is selected
local opened = false            -- narrow: the detail replaces the list
local detail = { key = nil, scroll = 0 }
local libver = 0
local W, H, mode = 0, 0, "wide"
local G = {}

local ROW_H = 60                -- list rows (4 dp steps)
local TRACK_H = 48              -- detail track rows
local HEAD_H = 52               -- the list pane's title row

local function geom()
  local g = G
  if mode == "wide" then
    g.nav_w = 264
    g.bar = 0
    g.player_h = 200
    g.lx = g.nav_w
    g.lw = max(340, min(440, floor((W - g.nav_w) * 0.42)))
    g.dx = g.lx + g.lw
    g.dw = W - g.dx
    g.dy, g.dh = 0, H
  else
    g.nav_w = 64
    g.bar = 64
    g.player_h = 0
    g.lx = g.nav_w
    g.lw = W - g.nav_w
    g.dx, g.dw = g.nav_w, W - g.nav_w
    g.dy, g.dh = HEAD_H, H - HEAD_H - g.bar
  end
  g.ly = HEAD_H
  g.lh = H - HEAD_H - g.bar
  g.dpad = mode == "wide" and 24 or 16
  g.dinner = g.dw - 2 * g.dpad
  return g
end

local function lower_has(q, ...)
  for i = 1, select("#", ...) do
    local v = select(i, ...)
    if v and v:lower():find(q, 1, true) then return true end
  end
  return false
end

local list_cache = {}
-- The list pane's entries for the current section and filter.
local function entries()
  local key = section .. "|" .. query .. "|" .. libver .. "|" .. (section == "queue" and qver or 0)
  if list_cache.key == key then return list_cache.list end
  local src
  if section == "albums" then src = albums
  elseif section == "artists" then src = artists
  elseif section == "songs" then src = songs
  elseif section == "playlists" then src = playlists
  else src = queue end
  local out = src
  if query ~= "" then
    local q = query:lower()
    out = {}
    for i, x in ipairs(src) do
      local ok
      if section == "albums" then ok = lower_has(q, x.name, x.artist, x.year)
      elseif section == "artists" or section == "playlists" then ok = lower_has(q, x.name)
      else ok = lower_has(q, x.title, x.artist, x.album, x.name, x.pl_title) end
      if ok then out[#out + 1] = section == "queue" and { t = x, qi = i } or x end
    end
  elseif section == "queue" then
    out = {}
    for i, x in ipairs(src) do out[i] = { t = x, qi = i } end
  end
  list_cache.key, list_cache.list = key, out
  return out
end

local function cur_entry()
  local l = entries()
  local st = lists[section]
  if st.sel > #l then st.sel = #l end
  if st.sel < 1 then st.sel = 1 end
  return l[st.sel], st.sel
end

-- What the detail pane shows: kind, ref, the track to mark.
local function detail_target()
  if pinned_now or section == "queue" then return "now" end
  local e = cur_entry()
  if not e then return "now" end
  if section == "albums" then return "album", e end
  if section == "artists" then return "artist", e end
  if section == "playlists" then return "playlist", e end
  if section == "songs" then
    if e.album_ref then return "album", e.album_ref, e end
    return "now"
  end
  return "now"
end

-- ---- the detail pane's content -------------------------------------------------------------------

local build_detail, hero_geom, HERO_BTNS
local function dcount(b)
  if b.type == "hero" then return #hero_geom(b) end
  if b.type == "rows" then return #b.list end
  return 0
end

HERO_BTNS = { { "Play", "Enter" }, { "Shuffle", nil }, { "Queue", "Ctrl+E" } }
local function hero_size() return floor(max(112, min(176, G.dinner * 0.3))) end

local function btn_w(bt) return ui.text_width(bt[1], "small") + 32 + (bt[2] and (ui.text_width(bt[2], "small") + 16) or 0) end

-- The buttons sit beside the art when they fit, else in a row under it.
local function hero_wraps()
  local total = -8
  for _, bt in ipairs(HERO_BTNS) do total = total + btn_w(bt) + 8 end
  return total > G.dinner - hero_size() - 24
end

local function hero_h() return hero_size() + 24 + (hero_wraps() and 56 or 0) end

hero_geom = function(b)
  local size = hero_size()
  local tx = size + 24
  local wraps = hero_wraps()
  local x, by = wraps and 0 or tx, wraps and (b.y + size + 16) or (b.y + size - 40)
  local boxes = {}
  for i, bt in ipairs(HERO_BTNS) do
    local w = btn_w(bt)
    if x + w > G.dinner then break end
    boxes[i] = { x, by, w, 40 }
    x = x + w + 8
  end
  return boxes, size, tx
end

build_detail = function(kind, ref)
  local key = kind .. tostring(ref) .. "|" .. G.dinner .. "|" .. libver .. "|" .. (kind == "playlist" and qver or 0)
  if detail.lay and detail.lay_key == key then return detail.lay end
  local L = { blocks = {} }
  local y = 20
  local function add(b) b.y = y; L.blocks[#L.blocks + 1] = b; y = y + b.h end
  add({ type = "hero", h = hero_h() })
  if kind == "album" then
    add({ type = "rows", kind = "track", list = ref.tracks, ctx = ref.tracks, ctx_name = ref.name, numbered = true,
          album_artist = ref.artist, row_h = TRACK_H, h = #ref.tracks * TRACK_H })
  elseif kind == "artist" then
    add({ type = "label", text = "ALBUMS", h = 36 })
    add({ type = "rows", kind = "album", list = ref.albums, row_h = ROW_H, h = #ref.albums * ROW_H })
    add({ type = "label", text = "SONGS", h = 44 })
    add({ type = "rows", kind = "track", list = ref.tracks, ctx = ref.tracks, ctx_name = ref.name, thumbs = true,
          row_h = ROW_H, h = #ref.tracks * ROW_H })
  elseif kind == "playlist" then
    local tl = load_playlist(ref)
    add({ type = "rows", kind = "track", list = tl, ctx = tl, ctx_name = ref.name, thumbs = true,
          row_h = ROW_H, h = #tl * ROW_H })
  end
  L.h = y + 16
  detail.lay, detail.lay_key = L, key
  return L
end

local function detail_rect(b, i)
  if b.type == "rows" then return 0, b.y + (i - 1) * b.row_h, G.dinner, b.row_h end
  if b.type == "hero" then
    local r = hero_geom(b)[i]
    if r then return r[1], r[2], r[3], r[4] end
  end
  return 0, b.y, G.dinner, b.h
end

local function view_h() return mode == "wide" and H or G.dh end

local function clamp_detail(L)
  detail.scroll = max(0, min(detail.scroll or 0, max(0, (L and L.h or 0) - view_h())))
end

local function clamp_list()
  local st = lists[section]
  st.scroll = max(0, min(st.scroll, max(0, #entries() * ROW_H - G.lh + 8)))
end

local function list_visible()
  local st = lists[section]
  local y = (st.sel - 1) * ROW_H
  if y < st.scroll then st.scroll = y end
  if y + ROW_H > st.scroll + G.lh then st.scroll = y + ROW_H - G.lh end
  clamp_list()
end

local function detail_visible(L)
  local s = detail.sel
  local b = s and L.blocks[s.b]
  if not b then return end
  local _, y, _, h = detail_rect(b, s.i)
  if b.type == "hero" then y, h = 0, b.y + b.h end
  local top = mode == "wide" and 0 or 0
  if y - 8 < detail.scroll + top then detail.scroll = y - 8 end
  if y + h + 8 > detail.scroll + view_h() then detail.scroll = y + h + 8 - view_h() end
  clamp_detail(L)
end

-- Make the detail follow the selection: a new target starts at the top.
local function sync_detail()
  local kind, ref, mark = detail_target()
  local key = kind .. tostring(ref)
  if detail.key ~= key then
    detail = { key = key, kind = kind, ref = ref, scroll = 0 }
  end
  detail.mark = mark
  return kind, ref
end

-- ---- navigation ----------------------------------------------------------------------------------

local function set_section(name)
  if name ~= section then
    section = name
    kv.set("section", name)
    query = ""
  end
  pinned_now, opened = false, false
  if name == "queue" and qpos > 0 then lists.queue.sel = qpos; list_visible() end
  redraw()
end

local function select_list(i)
  local l = entries()
  if #l == 0 then return end
  local st = lists[section]
  st.sel = max(1, min(#l, i))
  pinned_now = false
  list_visible()
  redraw()
end

local function index_of(list, t)
  for i, o in ipairs(list) do if o == t then return i end end
end

local function show_album(a, t)
  section = "albums"
  kv.set("section", section)
  query = ""
  lists.albums.sel = index_of(albums, a) or 1
  pinned_now = false
  sync_detail()
  if t then
    local L = build_detail("album", a)
    for bi, b in ipairs(L.blocks) do
      if b.type == "rows" then
        local i = index_of(b.list, t)
        if i then detail.sel = { b = bi, i = i } end
      end
    end
  end
  list_visible()
  redraw()
end

local function go_to_artist(name)
  for i, ar in ipairs(artists) do
    if ar.name == name then
      section = "artists"
      kv.set("section", section)
      query = ""
      lists.artists.sel = i
      pinned_now = false
      focus = "detail"
      if mode ~= "wide" then opened = true end
      list_visible()
      redraw()
      return
    end
  end
end

local function go_to_playing()
  local t = cur_t
  if not t or not t.album_ref then return end
  show_album(t.album_ref, t)
  focus = "detail"
  if mode ~= "wide" then opened = true end
  redraw()
end

local function open_detail()
  focus = "detail"
  if mode ~= "wide" then opened = true end
  local kind, ref = sync_detail()
  if kind ~= "now" and not detail.sel then
    local L = build_detail(kind, ref)
    detail.sel = { b = 1, i = 1 }
    if detail.mark then
      for bi, b in ipairs(L.blocks) do
        if b.type == "rows" then
          local i = index_of(b.list, detail.mark)
          if i then detail.sel = { b = bi, i = i } end
        end
      end
    end
  end
  redraw()
end

local function close_detail()
  if mode ~= "wide" and (opened or pinned_now) then opened, pinned_now = false, false end
  focus = "list"
  redraw()
end

local function page_tracks(kind, ref)
  if kind == "album" then return ref.tracks, ref.name end
  if kind == "artist" then return ref.tracks, ref.name end
  if kind == "playlist" then return load_playlist(ref), ref.name end
  return {}, ""
end

-- Enter on a list entry plays it (an album, artist or playlist from its
-- first song); Right / a second tap opens it in the detail pane.
local function activate_entry(i)
  local l = entries()
  local e = l[i]
  if not e then return end
  lists[section].sel = i
  if section == "songs" then
    play_list(songs, index_of(songs, e) or 1, "Songs")
  elseif section == "queue" then
    play_at(e.qi)
  else
    local list, name = page_tracks(section:sub(1, -2), e)
    play_list(list, 1, name)
  end
  redraw()
end

local function activate_detail(b, i)
  if b.type == "hero" then
    local list, name = page_tracks(detail.kind, detail.ref)
    if i == 1 then play_list(list, 1, name, false)
    elseif i == 2 then play_list(list, nil, name, true)
    else enqueue(list, false) end
  elseif b.type == "rows" then
    local x = b.list[i]
    if not x then return end
    if b.kind == "album" then
      show_album(x)
      focus = "list"
    else
      play_list(b.ctx, index_of(b.ctx, x) or i, b.ctx_name)
    end
  end
  redraw()
end

-- Detail arrows: rows by one, hero buttons side by side; Left from a row goes back to the list.
local function detail_nav(dx, dy)
  local kind, ref = sync_detail()
  if kind == "now" then
    if dx < 0 then close_detail() end
    return
  end
  local L = build_detail(kind, ref)
  local s = detail.sel
  if not (s and L.blocks[s.b] and dcount(L.blocks[s.b]) >= s.i) then
    detail.sel = { b = 1, i = 1 }
    detail_visible(L)
    redraw()
    return
  end
  local b = L.blocks[s.b]
  if b.type == "hero" then
    if dx ~= 0 then
      local i = s.i + dx
      if i < 1 then close_detail(); return end
      if i <= dcount(b) then s.i = i end
    elseif dy > 0 then
      for nb = s.b + 1, #L.blocks do if dcount(L.blocks[nb]) > 0 then s.b, s.i = nb, 1; break end end
    end
  else
    if dx < 0 then close_detail(); return end
    if dx > 0 then return end
    local i = s.i + dy
    if i >= 1 and i <= dcount(b) then s.i = i
    else
      local step = i < 1 and -1 or 1
      local nb = s.b + step
      while L.blocks[nb] and dcount(L.blocks[nb]) == 0 do nb = nb + step end
      if L.blocks[nb] then s.b, s.i = nb, step > 0 and 1 or (L.blocks[nb].type == "hero" and 1 or dcount(L.blocks[nb])) end
    end
  end
  detail_visible(L)
  redraw()
end

-- The tracks the focused thing stands for (Play next / Add to queue).
local function selected_tracks()
  if focus == "detail" then
    local kind, ref = sync_detail()
    if kind == "now" then return {} end
    local L = build_detail(kind, ref)
    local s = detail.sel
    local b = s and L.blocks[s.b]
    if not b or b.type == "hero" then return (page_tracks(kind, ref)) end
    local x = b.list and b.list[s.i]
    if not x then return {} end
    return b.kind == "album" and x.tracks or { x }
  end
  local e = cur_entry()
  if not e then return {} end
  if section == "songs" then return { e } end
  if section == "queue" then return { e.t } end
  if section == "playlists" then return load_playlist(e) end
  return e.tracks or {}
end

activate_selected = function()
  if focus == "detail" then
    local kind, ref = sync_detail()
    if kind == "now" then return false end
    local L = build_detail(kind, ref)
    local s = detail.sel
    local b = s and L.blocks[s.b]
    if not b then return false end
    activate_detail(b, s.i)
    return true
  end
  local e, i = cur_entry()
  if not e then return false end
  activate_entry(i)
  return true
end

-- ---- drawing -------------------------------------------------------------------------------------

local draw, on_press, on_drag, on_release, on_key
;(function()    -- its own function: Lua allows 200 locals per function
local hits, bar_box, vol_box = {}, nil, nil
local scrub_ms

local function hit(x, y, w, h, fn) hits[#hits + 1] = { x, y, w, h, fn } end

-- Hits clipped to a vertical band (scrolled content under a header can't be tapped).
local function chit(x, y, w, h, top, bottom, fn)
  local y0, y1 = max(y, top), min(y + h, bottom)
  if y1 > y0 then hit(x, y0, w, y1 - y0, fn) end
end

local function icon(c, kind, cx, cy, col, k)
  k = k or 1
  if kind == "play" then c:tri(cx - 6 * k, cy - 10 * k, cx - 6 * k, cy + 10 * k, cx + 11 * k, cy, col)
  elseif kind == "pause" then
    c:fill_rect(cx - 7 * k, cy - 9 * k, 5 * k, 18 * k, col, 1)
    c:fill_rect(cx + 2 * k, cy - 9 * k, 5 * k, 18 * k, col, 1)
  elseif kind == "next" then
    c:tri(cx - 7 * k, cy - 8 * k, cx - 7 * k, cy + 8 * k, cx + 4 * k, cy, col)
    c:fill_rect(cx + 4 * k, cy - 8 * k, 3 * k, 16 * k, col)
  elseif kind == "prev" then
    c:tri(cx + 7 * k, cy - 8 * k, cx + 7 * k, cy + 8 * k, cx - 4 * k, cy, col)
    c:fill_rect(cx - 7 * k, cy - 8 * k, 3 * k, 16 * k, col)
  elseif kind == "person" then
    c:fill_circle(cx, cy - 5, 5, col)
    c:fill_rect(cx - 9, cy + 3, 18, 8, col, 4)
  elseif kind == "search" then
    c:circle(cx - 2, cy - 2, 6, col, 2)
    c:line(cx + 2, cy + 2, cx + 7, cy + 7, col, 2)
  elseif kind == "back" then
    c:line(cx + 4, cy - 8, cx - 4, cy, col, 2)
    c:line(cx - 4, cy, cx + 4, cy + 8, col, 2)
  end
end

local function bars(c, cx, cy, col)
  for i = 1, 3 do
    local v = state == "playing" and (0.35 + 0.65 * math.abs(sin(beat * (1.3 + i * 0.7) + i * 1.7))) or (0.3 + i * 0.2)
    local bh = 14 * v
    c:fill_rect(cx + (i - 2) * 6 - 2, cy + 7 - bh, 4, bh, col, 1)
  end
end

-- The OS focus ring: 2 px accent, 8 dp radius.
local function ring(c, x, y, w, h) c:rect(x - 3, y - 3, w + 6, h + 6, "accent", 2, 10) end

-- A selected row, as the OS list draws it: a fill and, in the focused pane, an accent stripe.
local function row_sel(c, x, y, w, h, focused)
  c:fill_rect(x, y, w, h, focused and "sel" or "surface2")
  if focused then c:fill_rect(x, y, 4, h, "accent") end
end

local function now_title() return cur_t and display_title(cur_t) or "Nothing playing" end
local function now_sub()
  if not cur_t then return "" end
  local parts = { display_artist(cur_t) }
  if cur_t.album_ref and cur_t.album_ref.name ~= "Unknown album" then parts[#parts + 1] = cur_t.album_ref.name end
  return table.concat(parts, " · ")
end

local function shown_pos() return scrub_ms or pos end

local function progress(c, x, y, w, times_y)
  local frac = dur > 0 and min(1, shown_pos() / dur) or 0
  bar_box = { x, y - 16, w, 32 }
  c:fill_rect(x, y - 2, w, 4, "surface2", 2)
  if frac > 0 then c:fill_rect(x, y - 2, max(4, w * frac), 4, "accent", 2) end
  if stream and dur > 0 then c:fill_circle(x + w * frac, y, 6, "text") end
  if times_y then
    c:text(x, times_y, stream and mmss(shown_pos()) or "0:00", "dim", "small", "lm")
    c:text(x + w, times_y, (stream and dur > 0) and mmss(dur) or "-:--", "dim", "small", "rm")
  end
end

local function volume_slider(c, x, y, w)
  c:text(x, y, vol == 0 and "\u{F026}" or "\u{F028}", "dim", "small", "lm")
  local vx, vw = x + 36, w - 84
  vol_box = { vx, y - 16, vw, 32 }
  c:fill_rect(vx, y - 2, vw, 4, "surface2", 2)
  if vol > 0 then c:fill_rect(vx, y - 2, max(4, vw * vol / 100), 4, "text", 2) end
  c:fill_circle(vx + vw * vol / 100, y, 6, "text")
  c:text(x + w, y, vol .. "%", "dim", "small", "rm")
end

-- Shuffle, prev, play / pause, next, repeat across w px centred on cx.
local function transport(c, cx, cy, w, big)
  local step = w / 4
  local r = big and 28 or 20
  local k = big and 1.2 or 1
  local x0 = cx - 2 * step
  c:text(x0, cy, SHUF, shuffle and "accent" or "dim", "small", "cm")
  hit(x0 - 20, cy - 24, 40, 48, toggle_shuffle)
  icon(c, "prev", x0 + step, cy, "text", k)
  hit(x0 + step - 22, cy - 24, 44, 48, prev_track)
  c:fill_circle(cx, cy, r, "accent")
  icon(c, state == "playing" and "pause" or "play", cx + (state == "playing" and 0 or 2), cy, "on_accent", k)
  hit(cx - r - 4, cy - r - 4, 2 * r + 8, 2 * r + 8, toggle)
  icon(c, "next", x0 + 3 * step, cy, "text", k)
  hit(x0 + 3 * step - 22, cy - 24, 44, 48, next_track)
  local rx = x0 + 4 * step
  c:text(rx, cy, "\u{F079}", rep_mode ~= "off" and "accent" or "dim", "small", "cm")
  if rep_mode == "one" then c:text(rx + 13, cy - 11, "1", "accent", "small", "cm") end
  hit(rx - 20, cy - 24, 40, 48, cycle_repeat)
end

local function sec_icon(c, name, x, y, col)
  if name == "artists" then icon(c, "person", x, y, col)
  else c:text(x, y, SEC_ICON[name], col, "small", "cm") end
end

-- ---- sidebar ----

local function draw_player_side(c)
  local g = G
  local y0 = H - g.player_h
  local w = g.nav_w
  c:line(0, y0, w, y0, "border", 1)
  local art = 56
  if cur_t then
    draw_art(c, art_of_track(cur_t), now_title(), 16, y0 + 16, art, true, 8)
  else
    c:fill_rect(16, y0 + 16, art, art, "surface2", 8)
    c:text(16 + art / 2, y0 + 16 + art / 2, "\u{F001}", "dim", "small", "cm")
  end
  c:text(84, y0 + 30, fit(now_title(), w - 96, "body"), cur_t and (play_err and "err" or "text") or "dim", "body", "lm")
  c:text(84, y0 + 58, fit(play_err or now_sub(), w - 96, "small"), play_err and "err" or "dim", "small", "lm")
  hit(0, y0 + 8, w, 72, function()
    pinned_now = true
    focus = "detail"
    redraw()
  end)
  progress(c, 16, y0 + 98, w - 32, y0 + 120)
  transport(c, w / 2, y0 + 164, w - 48, false)
end

local function draw_nav(c)
  local g = G
  local w = g.nav_w
  c:fill_rect(0, 0, w, H - g.bar, "surface")
  c:line(w - 1, 0, w - 1, H - g.bar, "border", 1)
  for i, name in ipairs(SECTIONS) do
    local active = name == section
    if mode == "wide" then
      local y = 12 + (i - 1) * 48
      if active then
        c:fill_rect(8, y, w - 16, 44, focus == "nav" and "sel" or "surface2", 8)
        if focus == "nav" then c:fill_rect(8, y + 10, 4, 24, "accent", 2) end
      end
      sec_icon(c, name, 36, y + 22, active and "accent" or "dim")
      c:text(60, y + 22, SEC_LABEL[name], active and "text" or "dim", "body", "lm")
      local hint = (name == "queue" and #queue > 0) and tostring(#queue) or ("Ctrl+" .. i)
      c:text(w - 20, y + 22, hint, "dim", "small", "rm")
      hit(0, y, w, 48, function() set_section(name); focus = "list"; redraw() end)
    else
      local y = 8 + (i - 1) * 56
      if active then
        c:fill_rect(8, y, 48, 48, focus == "nav" and "sel" or "surface2", 8)
        if focus == "nav" then c:fill_rect(8, y + 12, 3, 24, "accent", 2) end
      end
      sec_icon(c, name, 32, y + 24, active and "accent" or "dim")
      hit(0, y, w, 56, function() set_section(name); focus = "list"; redraw() end)
    end
  end
  if mode == "wide" then
    local line = (scanning and not scanned) and "Scanning…" or (tag_left > 0 and ("Reading tags · " .. tag_left))
                 or (plural(#songs, "song") .. " · " .. plural(#albums, "album"))
    c:text(20, H - g.player_h - 20, fit(line, w - 40, "small"), "dim", "small", "lm")
    draw_player_side(c)
  end
end

-- ---- list pane ----

local function entry_text(e)
  if section == "albums" then return e.name, e.artist or "", e.year or ""
  elseif section == "artists" then
    return e.name, (#e.albums > 1 and (plural(#e.albums, "album") .. " · ") or "") .. plural(#e.tracks, "song"), ""
  elseif section == "playlists" then
    return e.name, e.tracks and plural(#e.tracks, "song") or base_of(dir_of(e.path)), ""
  elseif section == "queue" then
    local t = e.t
    return display_title(t), display_artist(t), tostring(e.qi)
  end
  return display_title(e), display_artist(e) .. ((e.album_ref and e.album_ref.name ~= "Unknown album") and (" · " .. e.album_ref.name) or ""), ""
end

local function entry_art(c, e, x, y, s)
  if section == "albums" then draw_art(c, art_of_album(e), e.name, x, y, s, false, 6)
  elseif section == "artists" then
    local first = e.albums[1]
    draw_avatar(c, first and art_of_album(first), e.name, x, y, s)
  elseif section == "playlists" then
    local list = load_playlist(e)
    local t = list[1]
    draw_art(c, t and (t.album_ref and art_of_album(t.album_ref) or art_of_track(t)), e.name, x, y, s, false, 6)
  elseif section == "queue" then draw_art(c, art_of_track(e.t), display_title(e.t), x, y, s, false, 6)
  else draw_art(c, art_of_track(e), display_title(e), x, y, s, false, 6) end
end

local function entry_playing(e)
  if not (cur_t and stream) then return false end
  if section == "albums" then return cur_t.album_ref == e end
  if section == "artists" then return display_artist(cur_t) == e.name end
  if section == "queue" then return e.qi == qpos end
  if section == "songs" then return e == cur_t end
  return false
end

local function draw_list(c)
  local g = G
  local x, w = g.lx, g.lw
  local st = lists[section]
  local l = entries()
  clamp_list()
  local top, bottom = g.ly, H - g.bar
  local i0 = floor(st.scroll / ROW_H) + 1
  local i1 = min(#l, floor((st.scroll + g.lh) / ROW_H) + 1)
  for i = i0, i1 do
    local e = l[i]
    local y = top + (i - 1) * ROW_H - st.scroll
    local selected = i == st.sel
    if selected then row_sel(c, x, y, w, ROW_H, focus == "list") end
    entry_art(c, e, x + 16, y + 8, 44)
    local title, sub, hint = entry_text(e)
    local playing = entry_playing(e)
    local rw = 0
    if playing then
      bars(c, x + w - 28, y + ROW_H / 2, "accent")
      rw = 40
    elseif hint ~= "" then
      rw = ui.text_width(hint, "small") + 24
      c:text(x + w - 16, y + 20, hint, "dim", "small", "rm")
    end
    local tw = w - 72 - 16 - rw
    c:text(x + 72, y + 19, fit(title, tw - 4, "body"), playing and "accent" or "text", "body", "lm")
    c:text(x + 72, y + 45, fit(sub, w - 72 - 16, "small"), "dim", "small", "lm")
    local idx = i
    chit(x, y, w, ROW_H, top, bottom, function()
      focus = "list"
      if section == "songs" or section == "queue" then activate_entry(idx)
      elseif mode ~= "wide" or st.sel == idx then select_list(idx); open_detail()
      else select_list(idx) end
    end)
  end
  if #l == 0 then
    local msg = query ~= "" and ("Nothing matches “" .. query .. "”")
                or (section == "queue" and "The queue is empty") or (section == "playlists" and "No .m3u8 playlists")
                or ("No " .. SEC_LABEL[section]:lower() .. " yet")
    c:text(x + w / 2, top + 48, fit(msg, w - 32, "small"), "dim", "small", "cm")
  end
  if #l * ROW_H > g.lh then
    local th = max(32, g.lh * g.lh / (#l * ROW_H))
    local ty = top + (g.lh - th) * (st.scroll / (#l * ROW_H - g.lh))
    c:fill_rect(x + w - 6, ty + 2, 3, th - 4, "border", 1)
  end
  -- The title row (drawn last: rows scroll under it).
  c:fill_rect(x, 0, w, top, "bg")
  c:line(x, top - 1, x + w, top - 1, "border", 1)
  c:text(x + 20, top / 2, SEC_LABEL[section], "text", "title", "lm")
  local tw = ui.text_width(SEC_LABEL[section], "title")
  local fw = max(120, min(200, w - tw - 56))
  local fx = x + w - 16 - fw
  if ui.text_width(SEC_LABEL[section], "title") + 40 + ui.text_width(tostring(#l), "small") < fx - x then
    c:text(x + 28 + tw, top / 2 + 2, tostring(#l), "dim", "small", "lm")
  end
  c:fill_rect(fx, 8, fw, 36, "surface", 8)
  c:rect(fx, 8, fw, 36, query ~= "" and "accent" or "border", 1, 8)
  icon(c, "search", fx + 20, 26, query ~= "" and "accent" or "dim")
  if query ~= "" then c:text(fx + 36, 26, fit(query, fw - 44, "small"), "text", "small", "lm")
  else c:text(fx + 36, 26, "Type to filter", "dim", "small", "lm") end
  hit(fx, 8, fw, 36, function()
    if query ~= "" then query = ""; lists[section].sel = 1; lists[section].scroll = 0; redraw()
    else ui.toast("Type to filter this list; Esc clears", 1500) end
  end)
end

-- ---- detail pane ----

local function draw_hero(c, b, ox, oy, top, bottom)
  local boxes, size, tx = hero_geom(b)
  local y = oy + b.y
  local kind, name, line2, meta
  local ref = detail.ref
  if detail.kind == "album" then
    draw_art(c, art_of_album(ref), ref.name, ox, y, size, true, 8)
    kind, name, line2 = "ALBUM", ref.name, ref.artist
    local m = {}
    if ref.year then m[#m + 1] = ref.year end
    m[#m + 1] = plural(#ref.tracks, "song")
    if ref.genre then m[#m + 1] = ref.genre end
    meta = table.concat(m, " · ")
  elseif detail.kind == "artist" then
    local first = ref.albums[1]
    draw_avatar(c, first and art_of_album(first), ref.name, ox, y, size, true)
    kind, name = "ARTIST", ref.name
    meta = plural(#ref.albums, "album") .. " · " .. plural(#ref.tracks, "song")
  else
    local list = load_playlist(ref)
    local srcs, seen = {}, {}
    for _, t in ipairs(list) do
      local src = t.album_ref and art_of_album(t.album_ref) or art_of_track(t)
      local k = src and (src[1] .. (src[2] or 0))
      if src and not seen[k] then seen[k] = true; srcs[#srcs + 1] = src end
      if #srcs == 4 then break end
    end
    if #srcs == 4 then
      local half = floor(size / 2)
      c:fill_rect(ox, y, size, size, "surface2", 8)
      for k = 1, 4 do
        local pic = get_pic(srcs[k], half, true)
        if pic then c:image(pic, ox + ((k - 1) % 2) * half, y + ((k - 1) // 2) * half, 0) end
      end
    else
      draw_art(c, srcs[1], ref.name, ox, y, size, true, 8)
    end
    kind, name = "PLAYLIST", ref.name
    meta = ref.err or plural(#list, "song")
  end
  local x = ox + tx
  local w = G.dinner - tx
  c:text(x, y + 10, kind, "dim", "small", "lm")
  c:text(x, y + 40, fit(name, w, "title"), "text", "title", "lm")
  local ly = y + 74
  if line2 and line2 ~= "" then
    c:text(x, ly, fit(line2, w, "body"), "accent", "body", "lm")
    local who = line2
    chit(x, ly - 16, min(w, ui.text_width(line2, "body")), 32, top, bottom, function() go_to_artist(who) end)
    ly = ly + 30
  end
  if meta then c:text(x, ly, fit(meta, w, "small"), "dim", "small", "lm") end
  for i, r in ipairs(boxes) do
    local bt = HERO_BTNS[i]
    local bx, by = ox + r[1], oy + r[2]
    c:fill_rect(bx, by, r[3], r[4], i == 1 and "accent" or "surface2", 8)
    local col = i == 1 and "on_accent" or "text"
    c:text(bx + 16, by + 20, bt[1], col, "small", "lm")
    if bt[2] then c:text(bx + r[3] - 12, by + 20, bt[2], i == 1 and "on_accent" or "dim", "small", "rm") end
    if focus == "detail" and detail.sel and detail.sel.b == 1 and detail.sel.i == i then ring(c, bx, by, r[3], r[4]) end
    local bi = i
    chit(bx, by, r[3], r[4], top, bottom, function()
      focus = "detail"
      detail.sel = { b = 1, i = bi }
      activate_detail(b, bi)
    end)
  end
end

local function draw_rows(c, b, bi, ox, oy, v0, v1, top, bottom)
  local i0 = max(1, floor((v0 - b.y) / b.row_h) + 1)
  local i1 = min(#b.list, floor((v1 - b.y) / b.row_h) + 1)
  local w = G.dinner
  for i = i0, i1 do
    local x = b.list[i]
    local y = oy + b.y + (i - 1) * b.row_h
    local rh = b.row_h
    local sel = detail.sel and detail.sel.b == bi and detail.sel.i == i
    if sel then row_sel(c, ox - G.dpad, y, w + 2 * G.dpad, rh, focus == "detail")
    elseif b.kind == "track" and detail.mark == x then c:fill_rect(ox - G.dpad, y, w + 2 * G.dpad, rh, "surface2") end
    local mid = y + rh / 2
    if b.kind == "album" then
      draw_art(c, art_of_album(x), x.name, ox, y + 8, 44, false, 6)
      c:text(ox + 56, y + 19, fit(x.name, w - 140, "body"), "text", "body", "lm")
      c:text(ox + 56, y + 45, plural(#x.tracks, "song"), "dim", "small", "lm")
      if x.year then c:text(ox + w, y + 20, x.year, "dim", "small", "rm") end
    else
      local playing = cur_t == x and stream ~= nil
      local tx
      if b.thumbs then
        draw_art(c, art_of_track(x), display_title(x), ox, y + 8, rh - 16, false, 6)
        if playing then
          c:alpha(0.6):fill_rect(ox, y + 8, rh - 16, rh - 16, "#000000", 6):alpha(1)
          bars(c, ox + (rh - 16) / 2, mid, "#ffffff")
        end
        tx = ox + rh - 4
      else
        if playing then bars(c, ox + 14, mid, "accent")
        else c:text(ox + 24, mid, tostring(x.num or i), "dim", "small", "rm") end
        tx = ox + 44
      end
      local title = nz(x.title) or x.pl_title or strip_ext(x.name)
      local artist = nz(x.artist) or x.pl_artist
      if b.album_artist and artist == b.album_artist then artist = nil end
      local col = playing and "accent" or "text"
      if artist and rh >= 52 then
        c:text(tx, y + 19, fit(title, w - (tx - ox), "body"), col, "body", "lm")
        c:text(tx, y + 45, fit(artist, w - (tx - ox), "small"), "dim", "small", "lm")
      elseif artist then
        local aw = min(floor(w * 0.35), ui.text_width(artist, "small"))
        c:text(tx, mid, fit(title, w - (tx - ox) - aw - 16, "body"), col, "body", "lm")
        c:text(ox + w, mid, fit(artist, aw, "small"), "dim", "small", "rm")
      else
        c:text(tx, mid, fit(title, w - (tx - ox), "body"), col, "body", "lm")
      end
    end
    local idx = i
    chit(ox - G.dpad, y, w + 2 * G.dpad, rh, top, bottom, function()
      focus = "detail"
      detail.sel = { b = bi, i = idx }
      activate_detail(b, idx)
    end)
  end
end

local function draw_now(c, x, y, w, h)
  local pad = 24
  local S = floor(max(96, min(w - 2 * pad, h - 280, 320)))
  local ax = floor(x + (w - S) / 2)
  local ay = y + 20
  if cur_t then
    draw_art(c, art_of_track(cur_t), now_title(), ax, ay, S, true, 8)
    hit(ax, ay, S, S, go_to_playing)
  else
    c:fill_rect(ax, ay, S, S, "surface", 8)
    c:text(ax + S / 2, ay + S / 2, "\u{F001}", "dim", "body", "cm")
  end
  local cx = x + w / 2
  local cw = min(w - 2 * pad, 440)
  local ty = ay + S + 28
  c:text(cx, ty, fit(now_title(), cw, "title"), cur_t and "text" or "dim", "title", "cm")
  if cur_t then
    local artist = display_artist(cur_t)
    c:text(cx, ty + 32, fit(artist, cw, "body"), "accent", "body", "cm")
    local aw = min(cw, ui.text_width(artist, "body"))
    hit(cx - aw / 2, ty + 16, aw, 32, function() go_to_artist(artist) end)
    local m = {}
    if cur_t.album_ref and cur_t.album_ref.name ~= "Unknown album" then m[#m + 1] = cur_t.album_ref.name end
    if cur_t.year then m[#m + 1] = cur_t.year end
    if track_meta ~= "" then m[#m + 1] = track_meta end
    c:text(cx, ty + 60, fit(play_err or table.concat(m, " · "), cw, "small"), play_err and "err" or "dim", "small", "cm")
  else
    c:text(cx, ty + 32, "Pick an album, artist or song", "dim", "small", "cm")
  end
  local py = ty + 96
  progress(c, cx - cw / 2, py, cw, py + 22)
  transport(c, cx, py + 70, min(cw, 320), true)
  local vy = py + 130
  if vy + 12 <= y + h then volume_slider(c, cx - cw / 2, vy, cw) end
  local sy = vy + 32
  if sy + 36 <= y + h then
    local label = sleep_ends > 0 and ("Sleep in " .. sleep_left() .. " min") or "Sleep timer"
    local bw = ui.text_width(label, "small") + ui.text_width("Ctrl+T", "small") + 44
    local bx = cx - bw / 2
    c:fill_rect(bx, sy, bw, 36, sleep_ends > 0 and "accent" or "surface2", 8)
    c:text(bx + 14, sy + 18, label, sleep_ends > 0 and "on_accent" or "text", "small", "lm")
    c:text(bx + bw - 12, sy + 18, "Ctrl+T", sleep_ends > 0 and "on_accent" or "dim", "small", "rm")
    hit(bx, sy, bw, 36, cycle_sleep)
  end
  local qy = sy + 64
  if qy + 60 < y + h and #queue > qpos then
    c:text(cx - cw / 2, qy, "UP NEXT", "dim", "small", "lm")
    local n = min(#queue - qpos, floor((y + h - qy - 16) / 48))
    for i = 1, n do
      local t = queue[qpos + i]
      local ry = qy + 16 + (i - 1) * 48
      draw_art(c, art_of_track(t), display_title(t), cx - cw / 2, ry + 6, 36, false, 6)
      c:text(cx - cw / 2 + 48, ry + 24, fit(display_title(t) .. "  ·  " .. display_artist(t), cw - 48, "small"), "text", "small", "lm")
      local qi = qpos + i
      hit(cx - cw / 2, ry, cw, 48, function() play_at(qi) end)
    end
  end
end

local function draw_detail(c)
  local g = G
  local kind, ref = sync_detail()
  local x0, w = g.dx, g.dw
  local top, bottom = g.dy, g.dy + g.dh
  if kind == "now" then
    draw_now(c, x0, top, w, g.dh)
  else
    local L = build_detail(kind, ref)
    clamp_detail(L)
    local ox, oy = x0 + g.dpad, top - detail.scroll
    local v0, v1 = detail.scroll - 20, detail.scroll + g.dh + 20
    for bi, b in ipairs(L.blocks) do
      if b.y + b.h >= v0 and b.y <= v1 then
        if b.type == "hero" then draw_hero(c, b, ox, oy, top, bottom)
        elseif b.type == "rows" then draw_rows(c, b, bi, ox, oy, v0, v1, top, bottom)
        elseif b.type == "label" then c:text(ox, oy + b.y + b.h - 12, b.text, "dim", "small", "lm") end
      end
    end
    if L.h > g.dh then
      local th = max(32, g.dh * g.dh / L.h)
      local ty = top + (g.dh - th) * (detail.scroll / (L.h - g.dh))
      c:fill_rect(x0 + w - 6, ty + 2, 3, th - 4, "border", 1)
    end
  end
  if mode ~= "wide" then
    -- The narrow detail's title row: back, and what it is.
    c:fill_rect(x0, 0, w, HEAD_H, "bg")
    c:line(x0, HEAD_H - 1, x0 + w, HEAD_H - 1, "border", 1)
    icon(c, "back", x0 + 24, HEAD_H / 2, "text")
    local label = kind == "now" and "Now playing" or ref.name
    c:text(x0 + 44, HEAD_H / 2, fit(label, w - 120, "title"), "text", "title", "lm")
    c:text(x0 + w - 16, HEAD_H / 2, "Esc", "dim", "small", "rm")
    hit(x0, 0, w, HEAD_H, close_detail)
  end
end

-- A narrow window's player: one row along the bottom.
local function draw_bar(c)
  local y0 = H - G.bar
  c:fill_rect(0, y0, W, G.bar, "surface")
  c:line(0, y0, W, y0, "border", 1)
  local frac = dur > 0 and min(1, shown_pos() / dur) or 0
  if frac > 0 then c:fill_rect(0, y0, W * frac, 2, "accent") end
  bar_box = { 0, y0 - 8, W, 18 }
  if cur_t then draw_art(c, art_of_track(cur_t), now_title(), 12, y0 + 10, 44, true, 6)
  else c:fill_rect(12, y0 + 10, 44, 44, "surface2", 6) end
  local tw = W - 68 - 160
  c:text(68, y0 + 20, fit(now_title(), tw, "body"), cur_t and "text" or "dim", "body", "lm")
  c:text(68, y0 + 46, fit(play_err or now_sub(), tw, "small"), play_err and "err" or "dim", "small", "lm")
  hit(0, y0 + 6, 68 + tw, G.bar - 6, function() pinned_now = true; opened = true; focus = "detail"; redraw() end)
  icon(c, "prev", W - 132, y0 + 32, "text")
  hit(W - 156, y0 + 8, 48, 52, prev_track)
  c:fill_circle(W - 84, y0 + 32, 22, "accent")
  icon(c, state == "playing" and "pause" or "play", W - 84 + (state == "playing" and 0 or 2), y0 + 32, "on_accent")
  hit(W - 110, y0 + 6, 52, 52, toggle)
  icon(c, "next", W - 36, y0 + 32, "text")
  hit(W - 60, y0 + 8, 48, 52, next_track)
end

local function draw_mini(c)
  hits, bar_box, vol_box = {}, nil, nil
  c:clear("surface")
  local pad, size = 12, min(56, H - 24)
  if cur_t then draw_art(c, art_of_track(cur_t), now_title(), pad, pad, size, true, 8)
  else c:fill_rect(pad, pad, size, size, "surface2", 8) end
  local tx = pad + size + 12
  c:text(tx, pad + 14, fit(now_title(), W - tx - pad, "body"), "text", "body", "lm")
  c:text(tx, pad + 42, fit(now_sub(), W - tx - pad, "small"), "dim", "small", "lm")
  local by = pad + size + 14
  if by + 8 < H then progress(c, pad, by, W - 2 * pad, nil) end
  if by + 64 < H then transport(c, W / 2, by + 40, min(W - 40, 280), false) end
end

local function draw_empty(c)
  local g = G
  local x, w = g.lx, W - g.lx
  local cy = (H - g.bar) / 2
  c:text(x + w / 2, cy - 40, "\u{F001}", "dim", "body", "cm")
  if scanning and not scanned then
    c:text(x + w / 2, cy, "Scanning the library…", "dim", "body", "cm")
    return
  end
  c:text(x + w / 2, cy, "No music yet", "text", "title", "cm")
  c:text(x + w / 2, cy + 36, fit("Copy .flac, .mp3 or .wav files (and .m3u8 playlists) to sd:/music", w - 40, "small"), "dim", "small", "cm")
  c:text(x + w / 2, cy + 62, fit("or home:/music, then Ctrl+R rescans", w - 40, "small"), "dim", "small", "cm")
end

draw = function(c, w, h)
  frame_no = frame_no + 1
  W, H = w, h
  local was = mode
  mode = (w >= 1000 and h >= 420) and "wide" or (w >= 380 and h >= 320) and "compact" or "mini"
  if was ~= mode then opened = false; detail.lay = nil end
  hits, bar_box, vol_box = {}, nil, nil
  if mode == "mini" then draw_mini(c); return end
  geom()
  c:clear("bg")
  if #songs == 0 and #playlists == 0 and not cur_t then
    draw_empty(c)
  elseif mode == "wide" then
    draw_detail(c)
    draw_list(c)
    c:line(G.dx, 0, G.dx, H, "border", 1)
  elseif opened or pinned_now then
    draw_detail(c)
  else
    draw_list(c)
  end
  draw_nav(c)
  if mode ~= "wide" then draw_bar(c) end
end

redraw = function() if view then view:redraw() end end

-- ---- input ----

local touch
local fling, fling_pane = 0, nil

local function inside(b, x, y) return b and x >= b[1] - 10 and x <= b[1] + b[3] + 10 and y >= b[2] and y <= b[2] + b[4] end
local function bar_ms(x) return dur * max(0, min(1, (x - bar_box[1]) / bar_box[3])) end
local function set_vol_x(x)
  audio.volume(floor(100 * max(0, min(1, (x - vol_box[1]) / vol_box[3])) + 0.5))
  refresh()
end

local function pane_at(x, y)
  local g = G
  if mode == "mini" or y >= H - g.bar or x < g.nav_w then return nil end
  if mode == "wide" then
    if x < g.dx and y >= g.ly then return "list" end
    if x >= g.dx and detail.kind ~= "now" then return "detail" end
    return nil
  end
  if opened or pinned_now then return detail.kind ~= "now" and y >= g.dy and "detail" or nil end
  return y >= g.ly and "list" or nil
end

local function scroll_pane(pane, v)
  if pane == "list" then
    local st = lists[section]
    st.scroll = v
    clamp_list()
    return st.scroll
  end
  detail.scroll = v
  clamp_detail(detail.lay)
  return detail.scroll
end

local function pane_scroll(pane) return pane == "list" and lists[section].scroll or detail.scroll end

on_press = function(c, x, y)
  fling = 0
  touch = { x0 = x, y0 = y, ly = y, lt = timer.now(), vy = 0, moved = false, region = "tap" }
  if inside(bar_box, x, y) and stream and dur > 0 then
    touch.region = "seek"
    scrub_ms = bar_ms(x)
    redraw()
  elseif inside(vol_box, x, y) then
    touch.region = "vol"
    set_vol_x(x)
  else
    local pane = pane_at(x, y)
    if pane then
      touch.region = pane
      touch.scroll0 = pane_scroll(pane)
    end
  end
end

on_drag = function(c, x, y)
  local t = touch
  if not t then return end
  if not t.moved and (math.abs(y - t.y0) > 10 or math.abs(x - t.x0) > 10) then t.moved = true end
  if t.region == "seek" then scrub_ms = bar_ms(x); redraw()
  elseif t.region == "vol" then set_vol_x(x)
  elseif (t.region == "list" or t.region == "detail") and t.moved then
    scroll_pane(t.region, t.scroll0 - (y - t.y0))
    local now = timer.now()
    t.vy = 0.5 * t.vy + 0.5 * ((y - t.ly) * 1000 / max(1, now - t.lt))
    t.ly, t.lt = y, now
    redraw()
  end
end

on_release = function(c, x, y)
  local t = touch
  touch = nil
  if not t then return end
  if t.region == "seek" then
    local ms = scrub_ms
    scrub_ms = nil
    if ms then seek_to(ms) end
    return
  end
  if t.region == "vol" then return end
  if t.moved then
    if (t.region == "list" or t.region == "detail") and math.abs(t.vy) > 250 and timer.now() - t.lt < 100 then
      fling, fling_pane = -t.vy, t.region
      anim_tick()
    end
    return
  end
  for i = #hits, 1, -1 do
    local hb = hits[i]
    if x >= hb[1] and x <= hb[1] + hb[3] and y >= hb[2] and y <= hb[2] + hb[4] then hb[5](); return end
  end
end

anim_tick = function()
  if not view or view:animating() or fling == 0 then return end
  view:animate(function(c, dt)
    if fling == 0 then return false end
    local before = pane_scroll(fling_pane)
    local after = scroll_pane(fling_pane, before + fling * dt)
    fling = fling * (0.94 ^ (dt * 60))
    if math.abs(fling) < 40 or after == before then fling = 0; return false end
  end)
end

local function set_query(q)
  query = q
  local st = lists[section]
  st.sel, st.scroll = 1, 0
  focus = "list"
  pinned_now = false
  if mode ~= "wide" then opened = false end
  redraw()
end

local K_UP, K_DOWN, K_RIGHT, K_LEFT, K_ENTER, K_ESC, K_BKSP = 17, 18, 19, 20, 10, 27, 8
local K_HOME, K_END, K_PGUP, K_PGDN, K_SPACE, K_DEL = 2, 3, 14, 15, 32, 127

on_key = function(c, key, text, mods)
  if mods & 0x0C ~= 0 then return end          -- Ctrl / Alt: window shortcuts
  if mode == "mini" then
    if key == K_SPACE or key == K_ENTER then toggle() end
    return
  end
  if key == K_SPACE and query == "" then toggle(); return end
  local in_detail = focus == "detail" and (mode == "wide" or opened or pinned_now)
  if in_detail and detail.kind == "now" then
    if key == K_LEFT then
      if mode == "wide" then focus = "list"; redraw() else seek(-10000) end
    elseif key == K_RIGHT then seek(10000)
    elseif key == K_UP then volume(5)
    elseif key == K_DOWN then volume(-5)
    elseif key == K_ENTER then toggle()
    elseif key == K_ESC or key == K_BKSP then pinned_now = false; close_detail() end
    return
  end
  if focus == "nav" then
    local idx = index_of(SECTIONS, section) or 1
    if key == K_UP and idx > 1 then set_section(SECTIONS[idx - 1]); focus = "nav"
    elseif key == K_DOWN and idx < #SECTIONS then set_section(SECTIONS[idx + 1]); focus = "nav"
    elseif key == K_RIGHT or key == K_ENTER then focus = "list"; redraw()
    elseif key >= 32 and key < 0xE000 and key ~= K_DEL and text and text ~= "" then set_query(query .. text) end
    return
  end
  if in_detail then
    if key == K_UP then detail_nav(0, -1)
    elseif key == K_DOWN then detail_nav(0, 1)
    elseif key == K_LEFT then detail_nav(-1, 0)
    elseif key == K_RIGHT then detail_nav(1, 0)
    elseif key == K_ENTER then if not activate_selected() then detail_nav(0, 0) end
    elseif key == K_ESC or key == K_BKSP then close_detail()
    elseif key == K_HOME or key == K_PGUP then detail.sel = nil; detail_nav(0, 0)
    elseif key >= 32 and key < 0xE000 and key ~= K_DEL and text and text ~= "" then set_query(query .. text) end
    return
  end
  -- The list.
  local st = lists[section]
  local n = #entries()
  if key == K_UP then select_list(st.sel - 1)
  elseif key == K_DOWN then select_list(st.sel + 1)
  elseif key == K_PGUP then select_list(st.sel - max(1, floor(G.lh / ROW_H) - 1))
  elseif key == K_PGDN then select_list(st.sel + max(1, floor(G.lh / ROW_H) - 1))
  elseif key == K_HOME then select_list(1)
  elseif key == K_END then select_list(n)
  elseif key == K_LEFT then focus = "nav"; redraw()
  elseif key == K_RIGHT then if n > 0 then open_detail() end
  elseif key == K_ENTER then activate_entry(st.sel)
  elseif key == K_ESC then
    if query ~= "" then set_query("") else focus = "nav"; redraw() end
  elseif key == K_BKSP then
    if query ~= "" then
      local len = utf8.len(query) or #query
      set_query(len > 1 and query:sub(1, (utf8.offset(query, len) or #query) - 1) or "")
    end
  elseif key >= 32 and key < 0xE000 and key ~= K_DEL and text and text ~= "" then
    set_query(query .. text)
  end
end
end)()

-- ---- scanning --------------------------------------------------------------------------------

local pending_open
local open_path          -- forward

local function after_index()
  build_index()
  for i, t in ipairs(queue) do queue[i] = by_path[t.path:lower()] or t end
  for i, t in ipairs(queue_orig) do queue_orig[i] = by_path[t.path:lower()] or t end
  if cur_t then cur_t = by_path[cur_t.path:lower()] or cur_t end
  for _, pl in ipairs(playlists) do pl.tracks = nil end
  libver = libver + 1
  detail = { key = nil, scroll = 0 }
end

-- Two passes after the window is up: list the folders (the library shows at
-- once, with cached tags), then read new files' tags and art a batch at a time.
local function scan()
  if scanning then return end
  scanning, scanned = true, false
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
        if i % 25 < 3 then redraw() end
        timer.after(10, batch)
      else
        scanning = false
        if #todo > 0 then
          after_index()
          save_cache()
        end
        redraw()
      end
    end
    batch()
  end)
end

-- ---- window ----------------------------------------------------------------------------------

local win = ui.window{
  title = "Music",
  ui.canvas{ id = "view", grow = 1, keys = true, drag = true, focus = true,
             on_draw = function(c, w, h) draw(c, w, h) end,
             on_press = function(c, x, y) on_press(c, x, y) end,
             on_drag = function(c, x, y) on_drag(c, x, y) end,
             on_release = function(c, x, y) on_release(c, x, y) end,
             on_key = function(c, k, t, m) on_key(c, k, t, m) end },
}
view = win:find("view")

local function cmd(id, title, keys, fn)
  win:command{ id = id, title = title, keys = keys, fn = fn }
end
cmd("toggle", "Play / pause", nil, toggle)
for i, name in ipairs(SECTIONS) do
  cmd("sec_" .. name, "Show " .. SEC_LABEL[name], "Ctrl+" .. i, function() set_section(name); focus = "list"; redraw() end)
end
cmd("prev", "Previous track", "Ctrl+Left", prev_track)
cmd("next", "Next track", "Ctrl+Right", next_track)
cmd("seek_back", "Seek back 10 s", "Ctrl+Aa+Left", function() seek(-10000) end)
cmd("seek_fwd", "Seek forward 10 s", "Ctrl+Aa+Right", function() seek(10000) end)
cmd("vol_up", "Volume up", "Ctrl+Up", function() volume(5) end)
cmd("vol_down", "Volume down", "Ctrl+Down", function() volume(-5) end)
cmd("mute", "Mute / unmute", "Ctrl+M", toggle_mute)
cmd("shuffle", "Shuffle on / off", "Ctrl+H", toggle_shuffle)
cmd("repeat", "Repeat: off / all / one", "Ctrl+L", cycle_repeat)
cmd("sleep", "Sleep timer: off / 15 / 30 / 60 min", "Ctrl+T", cycle_sleep)
cmd("now", "Now playing", "Ctrl+P", function()
  pinned_now = not pinned_now
  if pinned_now then focus = "detail"; if mode ~= "wide" then opened = true end else close_detail() end
  redraw()
end)
cmd("goto", "Go to the playing album", "Ctrl+G", go_to_playing)
cmd("play_next", "Play the selection next", "Ctrl+N", function() enqueue(selected_tracks(), true) end)
cmd("add_queue", "Add the selection to the queue", "Ctrl+E", function() enqueue(selected_tracks(), false) end)
cmd("remove_queue", "Remove the selected song from the queue", "Ctrl+X", function()
  local e = section == "queue" and focus == "list" and cur_entry()
  if e then remove_from_queue(e.qi) else ui.toast("Select a song in the Queue first", 1500) end
end)
cmd("clear_queue", "Clear the queue", nil, function()
  if stream then stream:close(); stream = nil end
  queue, queue_orig, qpos, queue_name, cur_t = {}, {}, 0, "", nil
  save_queue()
  changed()
  refresh()
end)
cmd("stop", "Stop", "Ctrl+S", stop)
cmd("filter", "Filter the list", "Ctrl+F", function()
  focus = "list"
  ui.toast("Type to filter; Esc clears", 1500)
  redraw()
end)
cmd("rescan", "Rescan the library", "Ctrl+R", scan)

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
    local pl, pi
    for i, p in ipairs(playlists) do if p.path:lower() == norm:lower() then pl, pi = p, i end end
    pl = pl or { path = norm, name = strip_ext(name) }
    local list = load_playlist(pl)
    if #list == 0 then ui.toast("Nothing to play in " .. pl.name, 2000); return end
    if pi then set_section("playlists"); lists.playlists.sel = pi end
    play_list(list, 1, pl.name)
    return
  end
  if not AUDIO_EXT[ext] then ui.toast("Music can't play ." .. ext .. " files", 2000); return end
  local t = by_path[norm:lower()]
  if t and t.album_ref then
    show_album(t.album_ref, t)
    play_list(t.album_ref.tracks, index_of(t.album_ref.tracks, t) or 1, t.album_ref.name)
    return
  end
  local dir = dir_of(norm)
  local list = {}
  local ok, ents = pcall(fs.list, dir)
  for _, e in ipairs(ok and ents or {}) do
    if not e.dir and AUDIO_EXT[ext_of(e.name)] then list[#list + 1] = track_for(dir .. "/" .. e.name) end
  end
  if #list == 0 then list[1] = track_for(norm) end
  table.sort(list, function(a, b) return sort_key(a.name) < sort_key(b.name) end)
  local start = 1
  for i, o in ipairs(list) do if o.path == norm then start = i end end
  play_list(list, start, base_of(dir))
  pinned_now = true
  focus = "detail"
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
-- Twice a second: the progress while playing, and volume / route / sleep
-- changes made elsewhere.
timer.every(500, function()
  if sleep_ends > 0 and timer.now() >= sleep_ends then
    sleep_ends, sleep_min = 0, 0
    if stream then stream:pause() end
    ui.toast("Sleep timer: playback paused", 2000)
    refresh()
    return
  end
  local ov, oroute, was = vol, route, state
  poll()
  if state == "playing" then beat = beat + 0.5 end
  if ov ~= vol or oroute ~= route or state == "playing" or was ~= state then redraw() end
end)
