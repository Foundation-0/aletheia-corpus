# Mission: Blinded External CLI R1 Audit of `EXP-HALO-LOOM-CREATIVE-PRIME` (`studies/halo_loom_creative_prime/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/halo_loom_creative_prime/` via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `qwen` `qwen4-max` or `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**!).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r1/` (`chmod -R u+w` any prior dir first; exclude `.lake/build` cache if present, include ALL `.py`, `.lean`, `.json`, `.md`, `halo_env/`, `truss_model/`, `SHA256SUMS` cleanly — zero weights/secrets!).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO hints to pass!):
   - Audit ALL scripts, `PREREGISTRATION.json`, `MODAL_SPEND_RECEIPT.json` (`$6.5931`, `ACTIVE_CONTAINERS=0`), `BASETEN_SPEND_RECEIPT.json` (`$0.002149`, `active_sandboxes=0`), `verify_halo_loom_w2.py`, `test_*.py`, `halo_env/`, `truss_model/`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`, and raw live H200 / Baseten receipts.
   - Specifically hunt for:
     - **XT-10 (`140/140` Lean `4.36.0` tasks):** Zero overlap across `64` unseen / `16` keep / `12` false / `48` harvest; genuine `0`-Choice `leanchecker --fresh RC=0`.
     - **XT-11 (Arms 0–3 `Gemma-4-31B-it`):** Exact reconciliation of raw H200 receipts with `p@1`/`p@4`, keep-set retention (`100%` of base `p@1`/`p@4`), false claims (`6/6/8/4`), NLL (`4.363/4.374/4.347`), McNemar/Fisher p-values (`0.3593`/`0.5078`/`0.2266`), Run 1 archived collapse (`gs=0.3275`), and honest `PARTIAL_PROMOTE_HONEST_BOUNDARY` (`KG2/3=False`).
     - **Baseten `gVisor` MicroVM & `XT-12` (`dw_adv_raw`):** Genuine live Baseten MicroVM receipts (`9/9` probes blocked, `32/32` real H200 proofs `fresh RC=0` & `decl_sha256` parity), genuine real H200 `dw_adv_raw` (`2/2` benign admit, `3/3` real adv rejected: `sorry_hack gs=0.2865`, `flipped cos=-0.036`, `stealth asym=1.934`, `GL16/O2 drift=0.0`, `warp<=0.082ms`), no synthetic rigging or post-hoc threshold tuning vs `PREREGISTRATION.json`.
     - **Verifier & Hygiene:** Strict JSON, dynamic KGs, `--skip-*` fail-closed `rc=1`, `16/16` non-tautological R5 controls, `0` bare asserts, `0` secrets/host paths/leaks.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`3x -I` bit-identical on `verify_halo_loom_w2.py` + `test_*.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R1 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_LOOM_W2_R1.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r1/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Modal/Baseten calls / ZERO GPU.** **ZERO edits** to `studies/halo_loom_creative_prime/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
