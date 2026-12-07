# Task: Fast Pure-Stdlib Finisher for M5a (`m5_lean_triage`) & M6a (`m6_harness_oracle`) Corpora (<=12 turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (pure Python stdlib — ZERO PyTorch), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT edit shared ledgers.

## Step 1 — Finish M5a (`track-s254-aletheia-micromodels/m5_lean_triage/`, `dataset_manifest.json` already written!)
1. Inspect `track-s254-aletheia-micromodels/m5_lean_triage/` in ONE command.
2. Ensure `test_build_lean_corpus.py` (`0` bare `assert`s) checks strict `track_group`/file disjointness across `train`/`val`/`test`, `R5` proof-body anti-leakage (`goal_text` never contains proof body), zero raw `/home/` paths, and deterministic rebuild — run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) — ALL PASS!
3. Write `<= 12 line` receipt `scratch/M5A_LEAN_CORPUS_RECEIPT.md` (`N_theorems`, `N_files`, `N_groups`, split counts, `proof_tier` & `tactic_family` counts, `B0_length_heur` held-out macro-F1, `3x -I` PASS, SHA-256s).

## Step 2 — Finish M6a (`track-s254-aletheia-micromodels/m6_harness_oracle/`)
1. Inspect `track-s254-aletheia-micromodels/m6_harness_oracle/` in ONE command (reuse any existing `build_oracle_corpus.py` if present!).
2. Run `build_oracle_corpus.py` (`python3 -I -B`) to export `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl` + `dataset_manifest.json` (`5` lanes, `h4_ml_restricted` + `disguised_h4`, `needs_batch_or_long_budget` from real logs, strict `group_id` disjointness across `65/15/20` splits, `B0_regex_rules` held-out test metrics, zero raw `/home/` paths!).
3. Ensure `test_build_oracle_corpus.py` (`0` bare `assert`s) passes **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`)!
4. Write `<= 12 line` receipt `scratch/M6A_ORACLE_CORPUS_RECEIPT.md` (`N_total`, split counts, real-log count, per-lane & `disguised_h4` counts, `B0_regex_rules` held-out macro-F1 & `disguised_h4` recall, `3x -I` PASS, SHA-256s).
