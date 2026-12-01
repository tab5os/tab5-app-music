# Music

`com.tab5os.music`: a first-party Tab5OS app. It was split out of the `tab5os` system image (see `tab5os/docs/app-split-plan.md`); its history comes from `tab5os/firmware/sys/apps/music/`.

## Features

- Library tabs (keys `1`-`5`): **Songs**, **Albums**, **Artists**, **Lists** (M3U8 / M3U / M4U playlists) and the play **Queue**. `Enter` opens an album, artist or playlist; the `← Back` row or `Bksp` returns. `Ctrl+F` filters what is listed.
- **Album art**: embedded ID3v2 APIC/PIC and FLAC PICTURE images, or a `cover`/`folder`/`front`/`album` `.jpg`/`.png` next to the tracks. It shows as the now-playing cover, album and artist art, playlist mosaics and thumbnails (mini player, Up next, the artist's album grid). Tracks without art get a generated cover.
- **Queue**: playing starts a queue from where you started (album, artist, playlist, songs). `N` plays the selection next, `A` adds it to the queue, `X` removes a queue entry; the queue survives restarts.
- Shuffle (`H`), repeat off / all / one (`L`), sleep timer (`T`), seek (`←`/`→`, or tap the bar), volume (`Ctrl+↑`/`↓`, `M` mutes), `V` toggles Now playing / browse, `G` goes to the playing album.
- Tags and art locations are cached in `data:/library.v3`, so a rescan (`Ctrl+R`) only reads new or changed files.

Needs firmware with app API level 4 (`ui.picture`, `c:image`, ranged `tb.fs.read`).

## Develop

Needs the Tab5OS app SDK (`tab5-sdk`): `uv tool install /path/to/tab5-sdk`.

```sh
tab5 pair 123456 --host tab5-xxxx.local    # once; the code is in the Tab5 status bar
tab5 check
tab5 run --watch                           # installs to /sd/apps/com.tab5os.music and relaunches on save
tab5 logs -f
tab5 test                                  # runs the selfcheck command
```

While this app is still built into the firmware, the built-in copy shadows the one `tab5 run` installs (a `com.tab5os.*` id in `/sys/apps` always wins). `tab5 run` warns about it. Test on a board running a firmware without the bundled copy.

## Release

```sh
tab5 pack && tab5 sign --key <first-party key>   # dist/com.tab5os.music-<version>.tba(.sig)
```
