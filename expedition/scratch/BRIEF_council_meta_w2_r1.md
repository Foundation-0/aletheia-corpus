# Mission: Blinded External CLI R1 Audit of `EXP-META-SAM31-FIREWALL-SCALE` (`studies/meta_sam31_firewall_scale/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall_scale/` via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `qwen` `qwen4-max` or `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**!).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/meta_scale_audit/r1/` (`chmod -R u+w` any prior dir first; include all `.py`, `.json`, `.jsonl` or bounded/manifest samples if huge—actually include all study files up to reasonable size and check `du -sh` first so snapshot is clean and complete, zero secrets!).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO hints to pass!):
   - Audit `firewall_core.py`, `verify_meta_firewall_scale.py`, `test_*.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `API_SPEND_RECEIPT.json`, `SHA256SUMS`, HALO `EnvironmentBase` harness, and `ft-meta` train/eval JSONL splits (`490`/`114` zero-overlap check).
   - Specifically hunt for:
     - Any hardcoded API spend or un-reconciled token/usage math in `API_SPEND_RECEIPT.json`,
     - Any silent resampling of failed VLM/SAM calls, cherry-picking, or prompt framing leakage in Arm A (`540` scenes) or Arm C (`64` scenes),
     - Exactness & non-vacuity of chiral `3^t` temporal swap hash (`72/72` catch, `0/72` FPR, `36/36` transpositions vs `0/36` commutative null), TV hysteresis (`0` vs `360`), and blind zero-oracle Arm C (`Girih Z[phi]`, `Sona gcd(m,n)`, `hist0ria W02/W04`),
     - Strict `verify_meta_firewall_scale.py` hardening: zero bare `assert`s, strict JSON (`object_pairs_hook`/`allow_nan=False`/`type(x) is int`), dynamic kill gates (`12/12`), non-tautological R5 controls (`16/16`), zero train/eval leakage in `1,812` `ft-meta` rows, and zero secret/host-path leaks.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`3x -I` bit-identical on `verify_meta_firewall_scale.py` + `test_*.py`, `mutate --guards require` on `firewall_core.py` & `verify_meta_firewall_scale.py`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R1 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_FIREWALL_SCALE_R1.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/meta_scale_audit/r1/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO edits** to `studies/meta_sam31_firewall_scale/` or `verification/AUDIT_LOG.md`. **ZERO Meta API calls / ZERO GPU.**
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
