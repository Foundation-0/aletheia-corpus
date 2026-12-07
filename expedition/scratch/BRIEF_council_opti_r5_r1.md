# Worker Brief: `council-opti-r5-r1` (Concurrent Blinded External Audit R1 of `Foundation-0/wc-opti` Round 05)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` (ZERO Claude on quant/RL/inference; native CLI -> native model; `scripts/ext_worker_run.py` fail-closed `rc=2`; clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!).

## Target
- Repo: `$HOME/Projects/wc-opti` (`Foundation-0/wc-opti`, `isPrivate=true`)
- Commit to verify: `711ccc1eb5df` (`round_05/` — already pushed `[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`)
- External CLI lane: **`commandcode`** with **`deepseek-v4-pro`** (fallback **`qwen`** CLI with **`qwen4-max`** ONLY if `commandcode` errors/429s — NEVER use non-ZDR free tiers on private repo, NEVER use Claude!).

## Audit Protocol
1. Confirm `$HOME/Projects/wc-opti` is at `711ccc1eb5df` (`git -C "$HOME/Projects/wc-opti" rev-parse HEAD`).
2. Create an isolated read-only snapshot of `$HOME/Projects/wc-opti/round_05/` under `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit/r1/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R a-w`).
3. Run an **adversarial, zero-trust blinded audit** via `scripts/ext_worker_run.py` checking:
   - Exact mathematical & statistical fidelity of Arm A (`D^* = Sigma^{1/4}|W|^{-1/2}`, `27/27`, `S12` overshoot `9/9`, `G2` `U_64` vs `Had.16.3` `NVFP4_g16` honest `FALSIFIED`), Arm B (cal-frozen per-projection selector `189/189` / `171/189`, `92.1%` oracle agree, `L2_gate_proj` `43.62 dB`, zero test-set leakage into calibration selector!), Arm C (`6/6` `ieee` FP32 Triton `<=1e-5`, `0.0` ortho, `ABBABAAB` geomean, `32/32` NVML, honest `G5`/`G6` `FALSIFIED`), and parity between raw Modal JSON, `STAGE1_VERDICT.json`, `ROUND_05_REPORT.md`, and `tests/`.
   - Strict JSON parsing, fail-closed checks, non-tautological R5 controls, `3x -I` parity, mutation coverage (`176/176`), zero diff against `round_01..04/`, zero secret/host-path/weight/pycache leaks.
   - Classify EVERY finding strictly as `P0` (invalid/fabricated/leaked), `P1` (must-fix audit/parity/verifier defect), or `P2` (minor/hardening note). Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
4. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit`).
5. Write full audit report (with CLI/model provenance inside the report ONLY, per `SOP-11`) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R05_R1.md`
6. Run `audit-check` `--safety-scan` on `AUDIT_WC_OPTI_R05_R1.md` (`0` secrets, `0` host paths).
7. **If R1 Verdict == `PASS` (`0 P0 | 0 P1`):** post a concise 5-line `[BLINDED PASS]` upgrade comment on `Foundation-0/wc-opti#2` referencing commit `711ccc1eb5df` + verdict + report SHA-256 (0 internal IDs/host paths/secrets). If `FAIL`, DO NOT post to GitHub — return exact P0/P1 list to `@coordinator` for immediate surgical fix!

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, key findings (if any), snapshot cleanup status, GitHub comment URL (if `PASS`), and `AUDIT_WC_OPTI_R05_R1.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
