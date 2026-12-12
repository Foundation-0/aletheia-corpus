# Receipt: `wave7-pr-publisher` — Continuous GitHub PR Wave 7 (Dec 11, 2026)

- **Auth & Guardrails:** Active account `orda-aska` (`gh auth status` OK); `0` pushes to `main`, `0` new org repos, `0` Lean builds, `apros` PR prose (`0` secrets, `0` host paths, `0` internal IDs, `WEIGHTS=0`).

## 1. `Moissanite-Labs/pc-wsc#10` (`feat/native-width-whitened-merge` -> `main`)
- **URL & Commit:** `https://github.com/Moissanite-Labs/pc-wsc/pull/10` @ `ad04c3f534b26b9b047bc577a7dec4cd6d3df896` (from `a40a15d1ef3482a8a02733384a26e57d7672091a`); `OPEN`/`CLEAN` (`0/0` repo workflows).
- **Path & Claims:** Orthogonal `studies/native_width_whitened_merge/` (`57` files, `0` overlap w/ `#2`–`#9`, `WEIGHTS=0`); `M5` closes `99.12%/96.82%/98.21%` of `G2/G3/G4` CE gap (`57.74%` CE / `74.78%` acc overall; beats `SVD` `50/60`; trails `Balanced-Product 2x` `47/60`); `0.7637` vs `0.8722 ms/1,024` (`-21.416/-9.148/-6.925%` time, `-38.372/-22.000/-15.421%` dense FLOPs).
- **Verification:** `SHA256SUMS` `56/56` OK; `aletheia` `PASS` (`57` files, `0` findings); `study.py` (`2,200` controls, oracle `e712365d1ed2...`); C11 `-O3` + `ASan/UBSan` byte-identical (`4,320` merges `<=4.20e-13`, `0` flips; raw-pair `<=7.21e-14`); `3x` isolated Python (`audit.py`, `encoding.py`, `mutations.py` `73/73`, `adversarial.py` `46/46`, `guards.py` `76/76`).

## 2. `Moissanite-Labs/siliquant#148` (`feat/smollm2-e8-2bpw-distilled-vnni` -> `main`)
- **URL & Commits:** `https://github.com/Moissanite-Labs/siliquant/pull/148` @ `4f3939e233854a64b8018c1af48cbd98aea70f1b` (fix `e15472b7149166937c691f48b95355d815fdff4b` + `origin/main` merge + `build_hub.py`); `OPEN`/`CLEAN`, live CI **10/10 green** (all `4` CodeQL jobs + `Verify BF16 TBE` + `Gemma Ball` + `3x CI/cpu-parity` + `hub-check`).
- **Fix & Parity:** `encode.c:120` explicit `(double)scale*(double)(y[p+a]-cand[a])` + updated `SHA256SUMS` (`encode.c` `1b254327b06c...`); `0` bit diffs on `14` layer-0 `p64`/`s64` matrices; `numeric.py` `3x`, `make smoke` ASan/UBSan, `native parity`/`sanitize` (`0-ULP` `1T/8T`, `65,536`/`23,040` `0` mismatches), `28/28` mutants `3x`, `batch-check` ASan/UBSan, `native/audit.py` `3x`, `build_hub.py --check` + `12/12` tests, `205/205` `SHA256SUMS`, `aletheia` `PASS` (`206` files).

## 3. Read-Only CI Pulse
- `Foundation-0/ground0#31` (`3f7911e672c1`): `OPEN`/`CLEAN` — **4/4** green (`CodeQL/Actions`, `CodeQL/Python`, `CodeQL`, `verify`).
- `aska-physical/funi-floors#11` (`6e40943913d8`): `OPEN`/`CLEAN` — **0/0** checks.
- `Moissanite-Labs/siliquant#147` (`ebc87494a7db`): `OPEN`/`UNSTABLE` — **5/6** green (`hub-check` failing: `docs/data.json` stale).
- `Moissanite-Labs/hone#7` (`4f0c49a068d0`): `OPEN`/`CLEAN` — **1/1** green (`Pure-Init Lean 4.36.0 Build & Zero-Axiom Audit`).
- `Moissanite-Labs/pc-wsc#9` (`918a7eb0c6d6`): `MERGED` — **0/0** checks.
- `1337isnot1337/solved-conjectures#1668` (`77968a0bbd3c`): `OPEN`/`DIRTY` (merge conflict) — **0/0** checks.
