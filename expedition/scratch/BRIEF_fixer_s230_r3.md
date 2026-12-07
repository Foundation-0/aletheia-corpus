# Brief: `fixer-s230-r3` — Surgical 1-Item CPU-Only Fix for `Track S230` (`S230-R3-M1` + `R3-L1..L5`, ZERO GPU!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU, preserve locked `PREREG.json` `8705ba42` & raw GPU `outcomes.json` `0ee71ac4` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R3.md` (`0H / 1M / 5L`)
- Track dir: `$HOME/Projects/expedition/track-s230-hinged-anna-gpu/`

## Mandatory Surgical Fixes
1. **`S230-R3-M1` (Exact Calculus Precision):** Fix `run_s230_hinged_anna_gpu.py:2090` (and regenerated `STAGE1_VERDICT.json` & `STAGE1_REPORT.md`): state accurately that $\phi''(t) > 0$ on ALL of $(0, 1]$ (its inflection root lies at $t^* \approx 1.53128 > 1$, i.e., $r^* \approx 4.6241$), while $g_{10}''$ is what is verified in-script — and add an exact rational proof witness confirming $\phi''(t) > 0$ on $(0, 1]$!
2. **`R3-L1..L5`:** Fix `r4` equality boundary label (`r_eff = 4` exact boundary vs strict counterexamples `r in {2,3}`), bind KG-1 top-level rank keys, harden `posix_spawn`/`fork`/`ctypes` in AST, add R5 NVML/VRAM-0 checks (leaving locked `PREREG.json` untouched!).
3. Verify: `--cpu-selftest` PASS, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`) PASS, `6x -I` R4 `--check` bit-identical PASS, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`.
4. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
