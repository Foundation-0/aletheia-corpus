# Brief: `fixer-s227-r1` — CPU-Only R1 Hardening Fix for `Track S227` (`S227-M1..M6` + `S227-L1..L8`, ZERO GPU Rerun!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU access, ZERO CUDA loads, ZERO modification of raw live GPU measurement JSON values!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S227-LABELFREE-K2-R1.md` (`0H / 6M / 8L`)
- Track dir: `$HOME/Projects/expedition/track-s227-labelfree-k2-zobolt/`

## Mandatory Fixes (Preserve Live GPU Raw Measurements & `PREREG.json` `62f00adb` Verbatim!)
Read `AUDIT-S227-LABELFREE-K2-R1.md` cleanly and resolve ALL `6 MED` (`S227-M1..M6`) AND `8 LOW` (`S227-L1..L8`):
- `S227-M1`: Offline `--check` validates `step0`/`LQ`/`sanity_nll`/`rot_mode`/NVML tokens (no passthrough!).
- `S227-M2`: Enforce exact `ppl == exp(nll)` consistency and strict equal-length checks (zero silent `zip` truncation!).
- `S227-M3`: Reject `1e999 -> inf` / non-finite float JSON parse bypasses (`parse_constant` + `math.isfinite` recursive validator).
- `S227-M4`: Harden full `ast.walk` against f-string / alias / `attrgetter` gaps per SOP-11 checklist.
- `S227-M5`: Persist rollback diagnostic fields & align `SNR` prose/labels transparently (keeping raw GPU JSON untouched where locked, or deriving cleanly into `STAGE1_VERDICT.json` + `STAGE1_REPORT.md`).
- `S227-M6`: Enforce NVML temp/power bounds & sanity checks offline.
- `S227-L1..L8`: Resolve all `8` LOW polish items cleanly.
- Verify:
  1. `--cpu-selftest` PASS (add R5 tests covering every newly hardened check!)
  2. `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --torch-selftest` PASS (CPU mock only!)
  3. `6x -I` R4 parity (`-B`, `-O -B`, `-B -W error` across sys+venv) `--check` bit-identical PASS!
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s227-labelfree-k2-zobolt --safety-scan --include-host-hygiene --strict-ancestors` PASS (`0` leaks/pycache).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with fixed IDs, selftest/R5/R4/3x `--check` SHAs, audit-check PASS) + `swarm_wait` in the SAME final turn.
