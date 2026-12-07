# Mission: Cross-Architecture Blinded External CLI R2 Audit of `EXP-BREV-POLYMERIZED-SM120` (`studies/brev_polymerized_sm120/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 was run by `hermes (tencent/hy4)` (`FAIL P0=0 | P1=2 | P2=8`), and all `10/10` findings have been fixed (`SHA256SUMS=a899ff95bb073ade15a905b95144b6bdccd9eceeeae1e586e6f8e54eb683d783`).
Run an independent **cross-architecture blinded R2 audit** via **`scripts/ext_worker_run.py`** using **`qwen`** (`qwen4-max`, `--max-session-turns 40 --max-wall-time 1200`; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r2/` (`chmod -R u+w` any prior dir first; include all study files cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read snapshot files in `<=500L` slices and independently verify:
     - Live `sm_120` CUDA PTX/SASS/`ncu` (`holoemit` `U_64` `0` spills, `14 used / 16 alloc` regs, `0` mismatches across `65,536` tiles, `bent_4` `946.9 GB/s` / `16x` PAR / `32/32 D_g`, `Had.16.3+ActGram-EF` `43/59`).
     - Real packed `uint8` `INT4`/`NVFP4` + live `Sinkhorn-JVP` (`12/12 OT!=I`) + dual-regime `constellation` (`KG5`: within-model NVFP4 PASS `3/3` mis / `2/3` raw at `p<=0.05` vs cross-model `4/6` regressed `FALSIFIED_CROSS_MODEL` surfaced honestly) + `r5_shuffled_cal` gated.
     - Arm 3 `SO(3)` Cayley+Strang-BCH (`diag_exp_neg_dH=0.078826`, `MH` unapplied `87.76%` drops, BCH slope `2.0049`, `OT E-W2 -99.06%`).
     - Full receipt verification (`37/37` receipts parsed incl. `nvidia_smi_q.txt`, `brev_instance_meta.json`, `brev_ls_post_delete_zero.txt`, UTC timestamps, `exec/active/billed` spend reconciliation, `.sass`/`.err`, `64`-bit NVML mask), `gate_verification_scope`, `20/20` R5 controls, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`3x -I` bit-identical on `verify_brev_poly_sm120.py` + `test_brev_poly_sm120.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R2 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_BREV_POLY_SM120_R2.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r2/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Brev calls / ZERO GPU.** **ZERO edits** to `studies/brev_polymerized_sm120/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
