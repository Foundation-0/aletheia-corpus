# Mission: 3-Architecture Blinded External CLI R3 Audit of `EXP-BREV-POLYMERIZED-SM120` (`studies/brev_polymerized_sm120/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 (`hermes/hy4`) and R2 (`qwen/qwen4-max`) caught verifier/scope issues that have all been closed (`SHA256SUMS=838fa12a6250a7fe2f033f6b4ac1cad3925121348746ead5ce5ea8612525fcb1`, `319/319` mutate, `29/29` R5).
Run an independent **3rd-architecture blinded R3 audit** via **`scripts/ext_worker_run.py`** using **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` + parallel `read_file`-only per AGENTS.md Rule 11; fallback `grok` `grok-4.7` if `vibe` hits `rc=3`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r3/` (`chmod -R u+w` any prior dir first; include all `.py`, `.ptx`, `.cu`, `.json`, `.txt`, `.md`, `SHA256SUMS` cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1/R2 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read the snapshot files (`read_file` parallel batches!) and verify:
     - Live Blackwell `sm_120` CUDA PTX/SASS/`ncu` (`holoemit` `U_64`, `bent_4`, `Had.16.3+ActGram-EF`) + `25` re-derived NVML/throughput/energy ratios + `37/37` parsed receipts (`brev_ls_post_delete_zero.txt`, `$6.3707/$5.5133` spend, `64`-bit NVML mask).
     - Real packed `uint8` `INT4`/`NVFP4` + live `Sinkhorn-JVP` (`ot_t.frob_dev_from_id` + `Arm3 marginal_err` gated) + honest `KG5` (`null_mismatched_gauge==raw_od` aliasing on `10/12` pairs disclosed, `MISMATCHED_NULL_ALIASED` fail-closed, `PARTIAL_SILICON_PASS_WITHIN_1OF2_DISTINCT_NULL_CROSS_FALSIFIED`).
     - Arm 3 `SO(3)` Cayley+Strang-BCH honest Euler-clamp / `eps_eff` / primal-only OT / `NVFP4` `4.50+32/K` bpw / `32/32` algebraic dominance disclosures.
     - `29/29` R5 controls, strict JSON, zero bare asserts, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`3x -I` bit-identical on `verify_brev_poly_sm120.py` + `test_brev_poly_sm120.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R3 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_BREV_POLY_SM120_R3.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r3/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Brev calls / ZERO GPU.** **ZERO edits** to `studies/brev_polymerized_sm120/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
