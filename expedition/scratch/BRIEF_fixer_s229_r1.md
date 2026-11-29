# Brief: `fixer-s229-r1` — CPU-Only R1 Hardening Fix for `Track S229` (`S229-M1`, `S229-M2`, `S229-L1..L10`, ZERO GPU Rerun!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU access, ZERO CUDA loads, preserve `PREREG.json` `d097472b` and raw GPU outcomes `5ebbcf46` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S229-ANNA-EPIJEPA-R1.md` (`0H / 2M / 10L`)
- Track dir: `$HOME/Projects/expedition/track-s229-anna-epijepa-gpu/`

## Mandatory Fixes
Read `AUDIT-S229-ANNA-EPIJEPA-R1.md` cleanly and close ALL `2 MED` (`S229-M1`, `S229-M2`) AND `10 LOW` (`S229-L1..L10`):
- **`S229-M1`:** Align `KG-2` verdict logic strictly and verbatim with locked `PREREG.json` (`d097472b`) — zero unpreregistered extra conjuncts — AND report seed `303` post-grok `96.26%` regression transparently in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` (overall verdict remains honestly `FALSIFIED` via `KG-3`!).
- **`S229-M2`:** Harden full `ast.walk` scanner against global `importlib`/reflection, exact-Q `Fraction**Fraction`/`operator` alias, and `ast.TryStar` (plus add R5 selftests for each!).
- **`S229-L1..L10`:** Resolve all `10` LOW polish items cleanly (NVML shutdown/Lock, `peak_vram_gib`/NVML totals validation, `"26"` vs `28` probe name, zero hardcoded PREREG/report literals, `_apply_unit_grad` docs, $T^2$ comment, Probe 0b `lr`, `hyg_full`, `_exact_det_q` squareness/`t2.batch_size`).
- Verify:
  1. `--cpu-selftest` PASS
  2. `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --torch-selftest` PASS (CPU mock only!)
  3. `6x -I` R4 `--check` bit-identical PASS!
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s229-anna-epijepa-gpu --safety-scan --include-host-hygiene --strict-ancestors` PASS (`0` leaks/pycache).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
