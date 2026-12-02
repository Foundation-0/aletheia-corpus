# Task: 3-Turn Fast Seal for M6 (`aletheia-harness-oracle`) + Extract M5 R2 Audit — ZERO Retrain!

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO model retraining, `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## STRICT 3-TURN PLAN (Finish in < 180s!)
- **Turn 1 (ONE single shell command):**
  1. Parse `scratch/M5_R2_AUDIT_vibe.log` (JSON array → extract final assistant text, normalize raw home paths to `$HOME`) and write to `verification/reports/M5_R2_AUDIT_SUMMARY.md` (printing its verdict line to stdout).
  2. Print `track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json` (`bb4b1dd2063a`, `9.5 KB`) + `ls -la track-s254-aletheia-micromodels/m6_harness_oracle/ $HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`.
  3. Run `test_build_oracle_corpus.py` & `test_harness_oracle.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`), `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m6_harness_oracle --safety-scan`, and `(cd $HOME/hf-releases/aletheia-micromodels/m6-harness-oracle && sha256sum -c SHA256SUMS)`.
- **Turn 2 (Parallel writes/edits):**
  1. Fix ONLY any test/hygiene failure seen in Turn 1 (e.g., raw `/home/` path, `config.json` SHA pinning, or test assertion sync — NEVER retrain or weaken any metric!).
  2. Write publication-grade `track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_REPORT.md` matching `STAGE_M6_VERDICT.json` verbatim (data provenance, 4-model multi-seed held-out test table across `task_lane`, `h4` overall & `disguised_h4`, `needs_batch` overall & real-runtime slice, honest Law-3/4 limitations, INT8 parity/latency, reproducibility commands & SHA-256s).
  3. Write `scratch/M6_SEAL_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
     - Line 1: `M5_R2_AUDIT_VERDICT` from `M5_R2_AUDIT_SUMMARY.md` + SHA-256.
     - Lines 2–18: M6 exact 4-model held-out test table (`B0_regex_rules`, `B1_tfidf_linear`, `B2_dense_mlp`, `M6_ergo_micro_moe` — `task_lane`, `h4` overall & `disguised_h4`, `needs_batch` overall & real-runtime), promoted winner + params + INT8 MiB + CPU p50/p99 ms + parity err, honest `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` results, and SHA-256s.
- **Turn 3:** If you edited any code/tests in Turn 2, re-run `3x -I` + `audit-check` once, append 1-line `S254-M6-VERIFIED` to `verification/AUDIT_LOG.md`, and stop immediately!
