# Receipt: `wave6-pr-publisher` — Rolling Continuous GitHub PR Wave 6 (Dec 11, 2026)

- **Auth & Guardrails:** Active account `orda-aska` (`gh auth status` OK); `0` pushes to `main`, `0` new org repos, `0` `lake build`s/`leanchecker` runs, `apros` prose across all 4 PRs (`0` host paths, `0` internal IDs, `0` secrets, `WEIGHTS=0`).
- **`ground0#30` CI Status:** `OPEN` — **37/37 checks `SUCCESS`** (`0` failing, `0` cancelled, `0` pending; `verify`, `Static Pure-Init`, `33x Lean 4.36.0 Kernel Replay`, `CodeQL`).

## 1. `aska-physical/funi-floors#11` (`feat/checkerboard-seismic-cert` -> `main`)
- **URL & Commit:** `https://github.com/aska-physical/funi-floors/pull/11` @ `6e40943913d8cd776099d7597059cf4a96027f68` (advances `#1`, `#2`, `#7`; `0` prior open PRs; `#3–#6` physical tests openly noted pending).
- **Verification:** `SHA256SUMS` `34/34` OK; `aletheia audit-check` `PASS` (`35` files, `0` leaks/bare asserts/safety findings); `check_all.sh` `PASS` (`verify.py` `13/13` controls, `23+4+10` unit tests, `case-20000`/`200000`, `12/12` checked-arithmetic rejections, `350/350` Python `3x` + `350/350` ASan/UBSan C11 mutations, stdout SHA-256 `dd1086352d07`).

## 2. `Moissanite-Labs/siliquant#148` (`feat/smollm2-e8-2bpw-distilled-vnni` -> `main`)
- **URL & Commit:** `https://github.com/Moissanite-Labs/siliquant/pull/148` @ `b4fd4c4db5414eb2d5f3e98fc060b53e8226be21` (source `07f8fbd8e45e` orthogonal in `studies/smollm2_e8_2bpw/` + `docs/data.json`, `docs/hub.html`; `WEIGHTS=0`).
- **Results & Limits:** `87.67 PPL` (`2.25 bpw`) & `82.12 PPL` (`2.50 bpw`), ~`103x`/`110x` below `Q2_K`, `552.89 tok/s` `4T` linear, `0-ULP`, `28/28` mutants; still `2.17x` FP32 (`>55 PPL`), `down_proj` alone `+0.4451` nats, `INT2 WS` leads `8T` full (`143.49` vs `123.56 tok/s`).
- **Verification:** `SHA256SUMS` `205/205` OK; `aletheia` `PASS` (`206` files); ASan/UBSan `make smoke` + `native/sanity.c` (`65,536` codewords, `23,040` dots, `0` mismatches); `build_hub.py --check` + `12/12` hub tests; live CI `5/6` green (`CodeQL` flagged `encode.c:120` `float*int->double` heuristic from `07f8fbd8e45e`).

## 3. `Foundation-0/ground0#31` (`feat/theorem-accrual-wave3-bedrock-600cell` -> `main`)
- **URL & Commit:** `https://github.com/Foundation-0/ground0/pull/31` @ `3f7911e672c1abfd8e795943fd96216b8d805a65` (`0` collisions with `#29`/`#30` except `SHA256SUMS`).
- **Accrued (`+810 []` Verified Lean Theorems + 2 Dossiers under `theorems/`):** `BedrockTheorems` (`57a59055c510`, `694/694 []` compiled / `543` public, `0/575` unused binders, `leanchecker --fresh RC=0`, `62/62` Python mutants, `32/32` `SHA256SUMS`); `HoneCore`/`SphereCoveringS3` (`Moissanite-Labs/hone#7` @ `4f0c49a068d0`, `116/116 []` exported + `98` `Arith` helpers, `leanchecker --fresh RC=0`, `s3_covering_and_e8_oracle.py` `PASS`); `smollm2-e8-voronoi-downproj-obstruction` (`verify_obstruction.py` `3x` `PASS`); `funi-floors-checkerboard-drift-switches` (`10/10` tests + `2` cases).
- **Verification:** `verify_ground0.py` `3x` `PASS` (`10044` checks, `0` findings); `verify_lean_packages.py` `3x` `PASS` (`32` pkgs, `7312` public, `0` disallowed); `SHA256SUMS` `364/364`; `aletheia` `PASS` (`365` files); live PR CI **4/4 `SUCCESS`**.

## 4. `1337isnot1337/solved-conjectures#1668` (`orda-aska:feat/brown-mol-exact-threshold` -> `main`)
- **URL & Commit:** `https://github.com/1337isnot1337/solved-conjectures/pull/1668` @ `77968a0bbd3c1b5b74377b11d725ae5c9834a6d1` (credits 206-vertex witness, proves sharp `r >= 41` threshold).
- **Verification:** `threshold.py` (`266` cells: `(100,22,121,23)`), `test_threshold.py` (`13` boundary IDs, `400` hulls, `28` controls), `check.py` intact, `mutations.py` `36/36` killed (`3x` isolated), `1,357`-page site check (`site.log`), `aletheia` `PASS` on all `9` diff files (`0` bare asserts/leaks).
