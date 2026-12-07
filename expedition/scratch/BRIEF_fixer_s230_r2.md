# Brief: `fixer-s230-r2` — CPU-Only R2 Closure Fix for `Track S230` (`S230-R2-M1` + `R2-L1..L7`, ZERO GPU Rerun!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU access, ZERO CUDA loads, preserve locked `PREREG.json` `8705ba42` and raw GPU outcomes `0ee71ac4` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R2.md` (`0H / 1M / 7L`)
- Track dir: `$HOME/Projects/expedition/track-s230-hinged-anna-gpu/`

## Mandatory Fixes
Read `AUDIT-S230-HINGED-ANNA-R2.md` cleanly and resolve **`S230-R2-M1`** AND any clean `R2-L1..L7` items:
- **`S230-R2-M1`:** Implement the exact executable pure-$\mathbb{Q}$ witness verification directly inside `run_s230_hinged_anna_gpu.py` (executed inside `--check` and `--cpu-selftest`, zero hardcoded prose assertions!) for EVERY `r_floor in {2, 3, 4}` counterexample witness AND `r_floor in {6, 10}` guarantee checks mentioned in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` — AND synchronize `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` strictly to the executed witness results!
- **`R2-L1..L7`:** Resolve clean non-blocking polish items where surgical and safe without altering locked `PREREG.json` or raw GPU outcomes (`0ee71ac4`).
- Verify:
  1. `--cpu-selftest` PASS (including R5 tests for the new exact witness checks!)
  2. `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --torch-selftest` PASS (CPU mock only!)
  3. `6x -I` R4 `--check` bit-identical PASS!
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s230-hinged-anna-gpu --safety-scan --include-host-hygiene --strict-ancestors` PASS (`0` leaks/pycache).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
