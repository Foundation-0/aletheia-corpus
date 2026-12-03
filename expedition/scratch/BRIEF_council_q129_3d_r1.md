# Brief: `@council-q129-3d-r1` — Blinded External R1 Audit of `Track S261 / EXP-Q129 Arm 3D` (`arm3d_whitened_platos_key/`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Scope (CPU-ONLY AUDIT — ZERO GPU RUNS!)
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3d_whitened_platos_key/`
- Scope: 3-architecture Whitened Procrustes (`W_white = Sigma_Y^{1/2} R Sigma_X^{-1/2}`) & Readout-Aligned Metric (`cka_readout_pullback` vs `mKNN_raw`) across `Qwen2.5-1.5B` <-> `Gemma-4-E2B` <-> `Inkling-2-Mini` (`6` directed pairs, `KG_3D_1..4`, honest `overall_pass=false`, `KG_3D_2` `6/6` FP KL drops Holm `p=0.0030`, `W_white` `91.8%` NMSE closure).
- Verify sealed parent anchors untouched: `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`).

## External CLI Routing (`SOP-11` / `H4` Non-Claude — HARD NO CLAUDE!)
- Primary external CLI: **`opencode`** (`opencode-go/glm-5.3` — 20x ZDR flat, RO audit).
- Fallback (if `opencode` fails/rate-limits): **`qwen`** (`qwen4-max` ONLY via `qwen` CLI, `<=450L` slices, `--max-session-turns 42 --max-wall-time 900s`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical statistical, experimental-design, split-leakage, causal-grafting, and verifier audit criteria and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q129_3d_r1_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q129_3d_r1_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run CPU-only router gates on target (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, ZERO GPU, ZERO modifications to target):
   - `3x` `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3d_whitened_platos_key/arm3d_verify.py --check --test` (or `/usr/bin/python3 -I -B` if pure stdlib — check imports!) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `21/21` R5 controls.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3d_whitened_platos_key --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST PASS (`0` findings).
3. Instruct the blinded external auditor to check deeply for:
   - **Train/Test Split Disjointness (CRITICAL — recall Arm 3C's `P1-1`!):** Verify strict surface + entity + target disjointness between Train and Test corpora across all 3 models!
   - **Mathematical & Statistical Rigor:** Verify exact `W_white = Sigma_Y^{1/2} R Sigma_X^{-1/2}` regularization/fit-on-train-only (zero test leakage!), exact NMSE closure formula (`91.8%` / `unit=94.2%`), exact `layer_perm_white` null construction, exact Holm-Bonferroni / NW-HAC / block-permutation p-values, exact FP causal graft hook (no target leak!), and `cka_readout_pullback` definition.
   - **Verifier / Security / Honest-Prose Rigor:** Check `O_NOFOLLOW`, `0700` staging, strict JSON, NVML telemetry, and exact match between `STAGE1_REPORT.md` and `STAGE1_VERDICT.json` (`overall_pass=false` strictly honored!).
4. Save full structured R1 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3D_R1.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
5. Append a concise 1-entry R1 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
7. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, exact blockers if any, report path + SHA-256) + `swarm_wait` in the same final turn.
