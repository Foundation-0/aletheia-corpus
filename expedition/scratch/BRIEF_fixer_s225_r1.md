# Brief: `fixer-s225-r1` — CPU-Only R1 Hardening Fix for `Track S225` (`M1..M3` + `L1..L9`, ZERO GPU Rerun!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU access, ZERO PyTorch CUDA loads, ZERO modification of live GPU measurement values!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S225-KV-SHOWDOWN-R1.md` (`0H / 3M / 9L`)
- Track dir: `$HOME/Projects/expedition/track-s225-kv-600cell-paley-had16/`

## Mandatory Fixes (Preserve Live GPU Raw Measurements Verbatim!)
Read `AUDIT-S225-KV-SHOWDOWN-R1.md` cleanly and resolve ALL `3 MED` (`M1..M3`) AND clean `LOW` (`L1..L9`) offline `--check` / AST / hygiene / NVML / doc-parity findings without altering or re-running live GPU measurements:
- `M1`: Offline `--check` validates `nvml.tokens_processed` & `sqnr` token counts against exact sum of per-arm/per-eval token counts.
- `M2`: Offline `--check` enforces `peak_vram_gib > 0.5` lower bound alongside `<= 4.5` upper bound (still honestly reporting `KG-4=False` for `4.515 GiB`).
- `M3`: Offline `--check` validates `calibrated_centroids` & calibration token accounting offline against exact JSON/schema invariants.
- `L1..L9`: Resolve every code/verifier/AST/NVML/prose polish item cleanly (`quant_calls_breakdown`, `arc_L_ans_vec`, temp ordering, `slqw` KG-3 chord, AST `getattr`, NVML `__enter__`/getter, `fstat`, literals, Lloyd tie, SLQW bias cast docs) while keeping raw live GPU JSON data completely untouched and honest (`FALSIFIED`, `KG-1=F/KG-2=T/KG-3=T/KG-4=F`).
- Verify:
  1. `--cpu-selftest` PASS
  2. `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --torch-selftest` PASS (lightweight mock CPU test only — ensure `<2 GiB` RAM, ZERO GPU!)
  3. `3x -I --check` (and `-I -O -B`, `-I -B -W error` R4 parity) bit-identical PASS
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s225-kv-600cell-paley-had16 --safety-scan --include-host-hygiene --strict-ancestors` PASS (zero `__pycache__`, zero leaks)
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with fixed IDs, selftest/R4/3x `--check` SHAs, audit-check PASS) + `swarm_wait` in the SAME final turn.
