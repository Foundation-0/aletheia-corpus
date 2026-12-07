# Mission: Close ALL `13/13` R2 Audit Findings (`P1=2, P2=11`) in `EXP-BREV-POLYMERIZED-SM120` at `$0.00` Extra Brev Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_BREV_POLY_SM120_R2.md` (bounded slices `<=120L`) and close **EVERY SINGLE ONE** of `P1-1..2` + `P2-1..11` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120/` cleanly, honestly, and at **`$0.00` Brev spend** (NEVER touch or alter any raw live `sm_120` receipts, `ncu`, `.ptx`/`.sass`, `brev_*`, or `results/*` JSONs!).

## Exact Closure Requirements (100% Honest Law-4 Scope)
1. **Blocking `P1-1` (`null_mismatched_gauge` Aliasing on `10/12` Pairs):**
   - Explicitly detect and disclose in `verify_brev_poly_sm120.py`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` that in the frozen live run `null_mismatched_gauge` aliased `raw_procrustes_od` (`w_od`) on `10/12` pairs (`nemotron`/`qwen` + `6/6` cross-model), remaining distinct ONLY on `gemma4_31b` within-model (`1/3`)!
   - NEVER claim `3/3` wins over an independent mismatched-gauge null! Instead, explicitly check `mis_r10 != raw_r10`, surface `mismatched_null_aliased_pairs=10/12` honestly, and gate within-model `constellation` (`KG5`) honestly on its true distinct comparisons (`2/3` win over `raw_procrustes_od`, `3/3` win over `r5_shuffled_cal`, `1/1` distinct `gemma4_31b` mismatched-gauge win, and `0/6` / `4/6` regressed `FALSIFIED_CROSS_MODEL`)!
2. **Blocking `P1-2` (Re-Derive ALL Headline Ratios + Gate `ot_t.frob_dev_from_id` & `Arm3 marginal_err` + R5 Controls):**
   - Inside `verify_brev_poly_sm120.py`, independently RE-DERIVE from raw counters/timings/energies (`bytes / time`, `tokens / joules`, `joules / duration`, `bent_4` PAR ratio, exact binomial sign-test `p`, Arm 3 `W2%` reductions) and assert exact reconciliation within strict tolerance (`1e-6` or exact rational!) against every stored headline metric — NEVER trust precomputed ratios blindly!
   - Explicitly gate `ot_t.frob_dev_from_id > 0` (non-trivial transport) AND `Arm3 marginal_err <= threshold` across all Sinkhorn-JVP couplings!
   - Add dedicated **R5 negative controls** inside `verify_brev_poly_sm120.py` proving that tampered derived ratios (`gb_per_s`, `tok/J`, `W2%`), degenerate `ot_t.frob_dev_from_id == 0`, excessive `Arm3 marginal_err`, or unflagged `mis_r10 == raw_r10` aliasing ALL fail closed!
3. **All `11` P2 Findings (`P2-1..11` — verify every item in `AUDIT_BREV_POLY_SM120_R2.md`):**
   - Explicitly disclose Arm 3 Euler-only `clamp(-50..50)/(-5..5)` & per-term Sinkhorn `eps` scope honestly in `STAGE1_REPORT.md` & `STAGE1_VERDICT.json`.
   - Re-label `bent_4` `32/32` dominance over `D_g` honestly as an **exact deterministic algebraic dominance** (`32/32` exhaustive affine group check, NOT an independent-sample statistical `p=2.33e-10`!).
   - Clarify `NVFP4` `4.50` packed payload vs `FP32` scale metadata (`effective_bpw` honestly stated), clarify primal-only OT scope, and clean all stale comments / hardcoded notes / `cu128` labels so code, verdict, and report match 100%!
4. **Full Re-Verification (`$0` Brev, `0` Local GPU):**
   - Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `verify_brev_poly_sm120.py` & `test_brev_poly_sm120.py`.
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120 --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Brev calls ($0.00 spend), ZERO local GPU, ZERO Claude, ZERO edits to raw live `sm_120` results/receipts.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `13/13` closure status, scoped verdict, R5 count, mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
