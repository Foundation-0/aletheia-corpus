# Brief: `fixer-s230-r1` — CPU-Only R1 Hardening Fix for `Track S230` (`S230-M1..M6` + `S230-L1..L9`, ZERO GPU Rerun!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU access, ZERO CUDA loads, preserve locked `PREREG.json` `8705ba42` and raw GPU outcomes `0ee71ac4` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R1.md` (`0H / 6M / 9L`)
- Track dir: `$HOME/Projects/expedition/track-s230-hinged-anna-gpu/`

## Mandatory Fixes
Read `AUDIT-S230-HINGED-ANNA-R1.md` cleanly and resolve ALL `6 MED` (`M1..M6`) AND `9 LOW` (`L1..L9`):
- `M1`: Bind static Rank-1 / `rank1_sepi_bits` cleanly inside `--check` (no unbound constants!).
- `M2`: Enforce all Probe 0 / Task 2 scalar bounds cleanly offline.
- `M3`: Align `KG-1` strictly with locked `PREREG.json` (`8705ba42`) without unpreregistered extra conjuncts (`1.1`, `0.5*r_floor`, per-seed) while transparently reporting diagnostic detail.
- `M4`: Harden full `ast.walk` scanner against builtins/attr/relative-import/int-Div bypasses (add R5 probes for each!).
- `M5`: Add R5 probes covering `KG-4` `hygiene_ok`/`r5_probes_ok` and schema/range rejections.
- `M6`: Scope `analytical_guarantee` cleanly in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` (explicitly noting `r=2..4` edge cases vs exact guarantee holding at `r in {6, 10}` without editing locked `PREREG.json`!).
- `L1..L9`: Resolve all `9` LOW polish items (`dup-def Assign`, PREREG bounds, zero hardcoded literals, NVML ctypes/shutdown, pre-scan hyg write, `float->Fraction`, underflow, unit-grad/t-test name, P0b `lr` note).
- Verify:
  1. `--cpu-selftest` PASS
  2. `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --torch-selftest` PASS (CPU mock only!)
  3. `6x -I` R4 `--check` bit-identical PASS!
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s230-hinged-anna-gpu --safety-scan --include-host-hygiene --strict-ancestors` PASS (`0` leaks/pycache).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
