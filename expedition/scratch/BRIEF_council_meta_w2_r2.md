# Mission: Cross-Architecture Blinded External CLI R2 Audit of `EXP-META-SAM31-FIREWALL-SCALE` (`studies/meta_sam31_firewall_scale/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 was run by `hermes (tencent/hy4)` (`FAIL P0=0 | P1=1 | P2=11`), and all `12/12` findings have been fixed (`SHA256SUMS=96f59ba635d83085c7d3c2e7eb7274c25771dee11a14014832221cbd99d8ad4e`).
Run an independent **cross-architecture blinded R2 audit** via **`scripts/ext_worker_run.py`** using **`qwen`** (`qwen4-max`, `--max-session-turns 40 --max-wall-time 1200`; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/meta_scale_audit/r2/` (`chmod -R u+w` any prior dir first; include all `.py`, `.json`, `.jsonl`, `.md`, `SHA256SUMS` cleanly — exclude huge PNG directories only if needed, OR include manifests + code + JSON/JSONL/MD cleanly while noting PNG hashes are verified via `SHA256SUMS`!).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read snapshot code/reports/manifests in `<=500L` slices and verify:
     - `firewall_core.py`, `verify_meta_firewall_scale.py`, `test_firewall_scale.py`, HALO `EnvironmentBase`, `API_SPEND_RECEIPT.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`.
     - Check train/eval split disjointness (`scene_id`, `png_sha256`, canonical `(prompt, target)` across all `1,812` SFT/DPO/GRPO rows), honest disclosure of `600/604` unique PNGs & `450` incomplete live responses, exact un-resampled ASR & chiral `3^t` / TV hysteresis / Arm C blind ratios, ancestor `O_DIRECTORY|O_NOFOLLOW`, keyed SYM-2P/Warp MAC, strict JSON + NFKC/homoglyph scorer, dynamic `12/12` KGs, `17/17` R5 negative controls, zero bare `assert`s, zero secrets/host paths.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`3x -I` bit-identical on `test_firewall_scale.py` & `verify_meta_firewall_scale.py --check`, `mutate --guards require` on `firewall_core.py` & `verify_meta_firewall_scale.py`, `audit-check --scripts --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R2 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_FIREWALL_SCALE_R2.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/meta_scale_audit/r2/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO edits** to `studies/meta_sam31_firewall_scale/` or `verification/AUDIT_LOG.md`. **ZERO Meta API calls / ZERO GPU.**
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
