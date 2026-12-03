# Brief: `@council-q129-3c-r2` — Blinded External R2 Re-Audit of `Track S261 / EXP-Q129 Arm 3C` (CPU-ONLY!)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context (CPU-ONLY AUDIT — ZERO GPU RUNS!)
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/`
- Prior R1 report (`qwen / qwen4-max`, `NEEDS-FIX`: `P0=0 | P1=1 | P2=9`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3C_R1.md` (`sha256:0b943b69...`).
- All `10/10` findings (`P1-1` strict C2 surface+entity+target+stem+prefix4 disjointness + live GPU rerun, `P2-1..9` incl. `host_resource_guard.py` wrapper, `k<m` `P_obl`, NW-HAC/CBB/MBB/block-perm/circ-shift `mKNN` p-values) were closed (`31/31` R5 controls).
- Verify sealed parent anchors untouched: `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`).

## External CLI Routing (`SOP-11` / `H4` Non-Claude — HARD NO CLAUDE!)
- Primary external CLI: **`qwen`** (`qwen4-max` ONLY via `qwen` CLI — `--max-session-turns 42 --max-wall-time 900s`, explicit instruction in blinded prompt to read files in `<=450`-line slices!).
- Fallback (if `qwen` fails/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (verify closure of `P1-1` strict C2 disjointness and `P2-1..9`, check for any regressions or subtle leakage) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q129_3c_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q129_3c_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run CPU-only router gates on target (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, ZERO GPU, ZERO modifications to target):
   - `3x` `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B <verifier> --check --test` (check exact verifier filename in dir!) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `31/31` R5 controls + `--torch-selftest` CPU PASS.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3C_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `10/10` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
