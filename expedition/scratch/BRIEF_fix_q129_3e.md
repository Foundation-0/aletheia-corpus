# Brief: `fix-q129-3e` (SOLE GPU WORKER — Close ALL 15/15 R1 Audit Findings on Track S261 / Q129-Arm3-E + Clean Guarded GPU Rerun)

## Mission
Fix ALL **`15/15` R1 findings (`P1-1..4` + `P2-1..11`)** documented in `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` (`sha256:22ce2f78...`) inside `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3e_simplex_polymer/`, re-run live guarded GPU verification cleanly (`K-06`), re-derive all JSON/Markdown artifacts, verify `3x -I -B --check --test` + `audit-check`, and leave `arm3e_simplex_polymer/` spotless for blinded R2 audit!

## Strict Rules & Host Guard (`K-06` / `SOP-20` / Law 3–5)
1. Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `profiles/engineer.md` (bounded slices).
2. Read `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` carefully (bounded slices) so EVERY SINGLE ONE of `P1-1..4` and `P2-1..11` is addressed thoroughly (zero skipped P2s!).
3. **CRITICAL `P1` FIXES (Highlight — verify exact line-level details from `AUDIT_S261_Q129_ARM3E_R1.md`):**
   - **`P1-1`:** Fix E4b live helper ablation metric consistency (`P(\n)` at `l_cross` vs `Inkling` unnormalized r-MSE / `final_layer_v_r` inconsistency) cleanly per `PREREG_ARM3E.md` + add domain-valid R5 test catching metric mismatch.
   - **`P1-2`:** Fix `KG_3E_2` (`2b`): remove hardcoded `sg_per_vs_prose_ok=False` + `0/p=1` when `n=0` harmonics and implement the preregistered `c->r` fallback (`PREREG §4`) + add domain-valid R5 test.
   - **`P1-3`:** Remove un-preregistered `or self_2x2_ok` escape hatch in `KG_3E_1` (`1a`) `:6258` + add domain-valid R5 test.
   - **`P1-4` (HIGHEST SCIENTIFIC IMPACT):** Fix `_run_siligemma2_stage_core:4602` `inv_full` denominator bug (`128.0` -> Gemma-4 proportional `512.0`, verifying `max err` drops to machine/quantization precision against Gemma-4 reference!) and re-run live `SiliGemma V2` comparison vs `Had.16.3` honestly (report the TRUE unconfounded numbers, whatever they turn out to be — Law 3/4 honesty!). Add a numerical parity unit/R5 test catching `128.0` vs `512.0`!
   - **ALL `P2-1..11`:** Fix every single P2 item listed in `AUDIT_S261_Q129_ARM3E_R1.md` cleanly.
4. **NEVER edit ANY of the `11` sealed parent/sibling anchors** (verify all 11 anchor SHAs remain exact!). If a `PREREG` amendment is strictly needed for provenance/R1-fix receipt (matching `Arm 3D` R1 fix style), append a clean timestamped R1-fix addendum preserving original sealed sections verbatim — otherwise keep `PREREG` immutable!
5. **1-Pass GPU & Low-RAM Staged Hygiene (`K-06`):**
   - Run `--cpu-selftest` + `<=2` `--torch-selftest` BEFORE live GPU execution!
   - Wrap live GPU runs via `host_resource_guard.py --exec --require-gpu-idle`, keep `VRAM <= 6.5 GiB`, `RSS < 2.5 GiB`, `alloc_post = 0`, `nvidia-smi < 50 MiB` post-exit, `20 Hz` NVML telemetry clean (`Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`), clean all temporary `0700` staging dirs!
   - **Skip `SmolLM2` completely**; `HF_HUB_OFFLINE=1` with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`; `PYTHONDONTWRITEBYTECODE=1`.

## Gates & Handoff (`SOP-17`)
1. Verify `3x -I -B arm3e_verify.py --check --test` is bit-identical across all 3 runs (including all new R5 controls!).
2. Verify `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3e_simplex_polymer" --safety-scan --include-host-hygiene` returns `0` findings / `0` leaks.
3. Verify `nvidia-smi < 50 MiB` post-exit and `0` `.pyc`/temp/weight leaks.
4. Append concise R1-fix receipt + SHAs to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (verify `audit_log_tail.md` hygiene).
5. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + `15/15` R1 status + NEW unconfounded `SiliGemma V2` vs `Had.16.3` & `KG_3E_1..4` verdicts + GPU/RAM peak + SHAs) and `swarm_wait` in the same turn.
