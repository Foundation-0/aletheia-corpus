# Mission: Close ALL `10/10` R1 Audit Findings (`P1=2, P2=8`) in `EXP-BREV-POLYMERIZED-SM120` at `$0.00` Extra Brev Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_BREV_POLY_SM120_R1.md` (bounded slices `<=120L`) and close **EVERY SINGLE ONE** of `P1-1..2` + `P2-1..8` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120/` cleanly, honestly, and at **`$0.00` Brev spend** (NEVER touch or alter any raw live `sm_120` silicon receipts, `ncu`, `.ptx`/`.sass`, `brev_*`, or `results/*` JSONs!).

## Exact Closure Requirements (100% Honest Law-4 Scope)
1. **Blocking `P1-1` (Honest Cross-Model `constellation` Scope & `KG5`):**
   - Explicitly surface and gate BOTH sub-regimes of `constellation` (`XT-08`) in `verify_brev_poly_sm120.py`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`:
     - **Within-model `NVFP4 FG+OT`:** `PASS` on `3/3` models (`0.99/1.00/0.92` vs `0.91/0.87/0.78`, `p<=0.0025`, shuffled `<=0.19`).
     - **Cross-model `constellation` (`6` pairs):** HONESTLY disclose & gate that `4/6` cross-model pairs had `FG+OT < raw_od` (`0.70..0.78` vs `0.85..0.94`, `p>=0.985`, including `Diag` forced onto `Gemma-4 O(d_h)`), tagging cross-model transfer `FALSIFIED_CROSS_MODEL` and overall `STAGE1_VERDICT` honestly scoped (e.g. `PARTIAL_WITHIN_MODEL_PASS_CROSS_MODEL_FALSIFIED` or exact preregistered scoped verdict rather than hiding cross-model behind `PASS`)!
2. **Blocking `P1-2` (Full Receipt Parsing & `gate_verification_scope`):**
   - Explicitly record `gate_verification_scope` in `STAGE1_VERDICT.json` AND `STAGE1_REPORT.md` (distinguishing host/silicon gates verified locally vs external CLI council gates audited separately — NEVER claim `external_cli_gates_required` passed inside the self-verifier!).
   - Parse and validate ALL ~16 raw receipts inside `verify_brev_poly_sm120.py`: `nvidia_smi_q*`, `brev_*` (`brev_ls_post_delete_zero.txt`, `brev_delete_done.txt`), `start_utc.txt`/`end_utc.txt`, `active_*` spend math, `.err` (assert empty/expected!) and `.sass` files (verify non-empty SASS disassembly & `0` spill instructions!).
3. **All `8` P2 Findings (`P2-1..8` — check exact lines in `AUDIT_BREV_POLY_SM120_R1.md`):**
   - Use preregistered `p<=0.05` threshold dynamically (never hardcoded `p<=0.0025`).
   - Reconcile `active_*` spend & `start_utc`/`end_utc` timestamps dynamically against `BREV_SPEND_RECEIPT.json`.
   - Fix NVML throttle mask / static return checks, exact `14 vs 16` register count match with `ptxas`/`ncu`, accurate Arm 3 Euler/MH labels, gate `r5_shuffled_cal`, and sync every prose sentence & static note in `STAGE1_REPORT.md`.
   - Add R5 negative controls for the newly parsed receipts (`brev_ls` non-zero instance, non-empty `.err`, tampered cross-model metric, tampered `active_*` spend)!
4. **Full Re-Verification (`$0` Brev, `0` Local GPU):**
   - Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_brev_poly_sm120.py` and `test_brev_poly_sm120.py` (bit-identical output!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120 --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Brev calls ($0.00 spend), ZERO local GPU, ZERO Claude, ZERO edits to raw live `sm_120` results/receipts.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `10/10` closure status, scoped verdict, newly parsed receipt count, R5 count, mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
