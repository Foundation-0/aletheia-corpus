# Independent Blinded R2 Verification Audit — M6-v2 (`aletheia-harness-oracle`, Read-Only)

Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial auditor conducting an R2 re-audit after prior R1 findings (P1 KG-1/KG-2 failure, INT8 parity 0.2326, p99 33.4 ms, and test/verdict contradictions).
Use ONLY parallel `read_file` calls (NO shell commands) and read all 5 files in ONE parallel batch, then emit your concise verdict immediately.
Read ALL five sealed files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/`:
1. `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/train_harness_oracle.py`
2. `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/oracle_infer.py`
3. `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/test_harness_oracle.py`
4. `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json`
5. `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_REPORT.md`

## Adversarial Checklist
1. **Zero Leakage & Honest Val-Only Promotion:**
   - Are `train`/`val`/`test` strictly group-disjoint and fail-closed?
   - Are ALL TF-IDF/vectorizer/feature parameters fit strictly on `train` (zero `val`/`test` leakage)?
   - Was winner `B2_dense_mlp` promoted strictly by preregistered `val` composite without test-peeking?
2. **Joint All-Head INT8 Quantization Parity & Latency (`< 5 ms`):**
   - Does `train_harness_oracle.py` + `oracle_infer.py` compute genuine per-row INT8 quantization across ALL heads (`task_lane`, `h4_ml_restricted`, `needs_batch_or_long_budget`) with `max_abs_err <= 0.05` and `lane_f1_diff <= 0.01`?
   - Is `oracle_infer.py` genuine zero-dep inference with pre-parse SHA-256 verification of `config.json` & `model_*.json` against `SHA256SUMS` and authentic `p50/p99` timing?
3. **Test Suite Integrity & R1 Contradiction Closure:**
   - Zero bare `assert`s, zero tautologies, zero contradictions between `test_harness_oracle.py` and `STAGE_M6_VERDICT.json`?
   - Does the test suite independently re-derive ID-aligned metrics from shipped INT8/FP32 artifacts and verify `R5_null` + `KG-1` (`PARTIAL`) / `KG-2` (`PASS`) / `KG-3` (`PASS`) honestly?
4. **Report Consistency, Law-4 Caveats, & Safety Hygiene:**
   - Do ALL numbers in `STAGE_M6_REPORT.md` match `STAGE_M6_VERDICT.json` verbatim?
   - Is the `KG-1=PARTIAL` (`task_lane` `+0.0063 < +0.05` stretch) caveat honestly disclosed without spin?
   - Zero raw user home paths or secrets?

## Required Output Format (Concise)
- `R2_AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line status for each of the 4 checklist areas
- `DEFECTS:` numbered list with exact `file:line` and severity (`P0` blocking / `P1` material / `P2` minor), or `DEFECTS: NONE`.
