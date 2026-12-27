Cross-family offline macOS ARM64 audit of `80aeb18c` (independent Claude Opus 5.6 and Codex reviews) passes unanimously:

- `10/10` `SHA256SUMS` OK; `./r4.sh` (`35202197...`) and `HOLDOUT=1 ./r4.sh` (`a2a3fbf4...`) both pass across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- `shared_fixture.py --emit` reproduces exact `sha256: ff5ecfa0a403ca1c55207782d325777aaedc3056c261660dc5644cc3bb46754c` (`144/144` masks).
- Independent `6.11M` bisected FP32 boundary checks find `0` violations (`min sH/(R||q||_2) = 1.000976277` at `1025/1024`), `5/5` gate mutants are caught, and all `786,432` head-clusters (`2,048/2,048` iso `128K`, `0/2,048` aniso `65x`, `8,192/8,192` iso `512K`) show `0` FP64 violations.

Two non-blocking integration notes:

- With code `255`, `ball = +Inf`, and `box = 7`, `choose_half` returns `NaN` without reading the box (failing closed rather than returning `7` from a plain `min`).
- A passing gate code skips reading the box, so integrators need index-time scale validation and immutable MAC binding to catch any corrupt box.

We are integrating `shared_fixture.py` into our live M1 Max Metal `WD-CSD v6` benchmark for bit-identical cross-silicon active-mask parity.

