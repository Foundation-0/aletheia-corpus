# Mission: Blinded External CLI R1 Audit of `EXP-BREV-POLYMERIZED-SM120` (`studies/brev_polymerized_sm120/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120/` via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**!).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r1/` (`chmod -R u+w` any prior dir first; include all `.py`, `.ptx`, `.cu`, `.json`, `.txt`, `.md`, `SHA256SUMS` cleanly; zero weights, zero secrets!).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO hints to pass!):
   - Audit ALL scripts, CUDA/PTX sources, receipts, results, `verify_brev_poly_sm120.py`, `test_brev_poly_sm120.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `BREV_SPEND_RECEIPT.json`, `brev_ls_post_delete_zero.txt`, and `SHA256SUMS`.
   - Specifically hunt for:
     - **Arm 1 (Live Blackwell `sm_120` `holoemit` `U_64` `.ptx` + `bent_4`):** Was the EXACT Lean-emitted `U_64` `.ptx` loaded and executed on live `sm_120` silicon (not a fake CPU mock or silent fallback)? Are `ptxas RC=0`, `0`-spill/`LDL=0`/`STL=0`, `3/3` `ncu` CC12 metrics, `0` mismatches (`80` vecs + `65,536` tiles, `FP64=0.0`), `NVML` `292.5W` / `98,725 tok/J` / `thr=0x0`, and `bent_4` `16x`/`64x` PAR + `32/32` `D_g` (`p=2.33e-10`) + `Had.16.3+ActGram-EF` (`43/59`) all genuinely backed by raw receipts?
     - **Arm 2 (2026 Models `Nemotron-3.5-30B`, `Qwen3.5-27B`, `Gemma-4-31B` + Real Packed `INT4`/`NVFP4` + Live `Sinkhorn-JVP` + `constellation`):** Is bit-packing genuinely packed & dequantized (`0` fake-quant smuggling)? Is `Sinkhorn-JVP` genuinely non-trivial (`12/12 OT!=I`)? Are `FP64` Free-Gauge invariance checks, `ΔNLL` reductions (`-76%`, `-39%`, `-98.5%`), honest `Gemma-4 INT4` identity note, and `NVFP4 FG+OT` alignment comparisons (`p<=0.0025`, shuffled `<=0.19`) all exact and non-cherry-picked?
     - **Arm 3 (`SO(3)` Cayley + Strang-BCH vs Euler / Gram-Schmidt):** Are `0` NaNs, orthogonality `1.3e-15`, BCH slope `2.0049`, MH `0.9931 vs 0.0788`, and `OT E-W2 -99.06% / T-W2 -85.30%` honestly derived without synthetic rigging?
     - **Verifier & Spend Hygiene:** `verify_brev_poly_sm120.py` strict JSON, dynamic `7/7` KGs, `14/14` non-tautological R5 controls, `0` bare asserts, `BREV_INSTANCES=0` verified, `$6.37` upper (`$5.51` active) spend math verified, zero secrets/host paths/leaks.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`3x -I` bit-identical on `verify_brev_poly_sm120.py` + `test_brev_poly_sm120.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R1 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_BREV_POLY_SM120_R1.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/brev_sm120_audit/r1/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Brev provisioning / ZERO local GPU.** **ZERO edits** to `studies/brev_polymerized_sm120/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
