# Task: Stage M6a — Build Dispatch, Turn-Budget, & Semantic-Policy Corpus for M6 (`aletheia-harness-oracle`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (pure Python stdlib — ZERO PyTorch, ZERO model weight loads), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers yet.

## Speed Discipline (<= 12 turns, < 240s!)
Write ONE batch Python builder script `track-s254-aletheia-micromodels/m6_harness_oracle/build_oracle_corpus.py` (stdlib only, `0` bare `assert`s) and run it cleanly.

## Scientific Goal (Pre-Launch Task Complexity, Batch-Script Risk, & Semantic Policy-Class Router)
Mine ALL real task prompts, briefs, & dispatch outcomes across our workspace:
- **Sources on disk:**
  - `$HOME/Projects/expedition/scratch/PROMPT_*.md`, `$HOME/Projects/expedition/scratch/BRIEF_*.md`, and matching execution logs/outcomes (`scratch/*.log` + `transcript.jsonl` `[ext_worker_run]` lines with exact `rc`, `elapsed_s`, `rc=53` max-turns, `rc=55` wall-timeout!)
  - `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` & `cartography/frontier_portals.md` & `verification/AUDIT_LOG.md` (for rich task-description diversity across ML/quant/inference, pure-Lean/math, systems/UI/hooks, excavation/cartography, and upstream PR lanes!)
  - `$HOME/.gemini/config/plugins/aletheia-research/hooks/hygiene_policy.json` (the Tier-0 deterministic H4 keyword patterns — so we can construct BOTH standard AND **disguised/paraphrased semantic-risk contrasts** that evade naive regex keywords while genuinely touching ML/RL/quantization/inference!).
- **Strict Privacy & Hygiene:** Scrub ALL raw `/home/` paths, secrets, and specific external vendor/product names into canonical domain/lane tokens (`LANE_ML_QUANT_INFERENCE`, `LANE_FORMAL_LEAN_MATH`, `LANE_SYSTEMS_UI_HOOKS`, `LANE_EXCAVATION_RESEARCH`, `LANE_UPSTREAM_PR_OPS`) so the corpus is 100% clean, portable, and Apache-2.0 publishable!
- **Multi-Task Labels:**
  1. **`task_lane` (`5` classes):** `LANE_ML_QUANT_INFERENCE`, `LANE_FORMAL_LEAN_MATH`, `LANE_SYSTEMS_UI_HOOKS`, `LANE_EXCAVATION_RESEARCH`, `LANE_UPSTREAM_PR_OPS`.
  2. **`h4_ml_restricted` (binary `0/1`):** whether the task semantically involves ML, RL, post-training, quantization, model architecture, or inference stacks (including an explicit `disguised_h4` test slice where Tier-0 regex keywords are paraphrased — proving semantic recall lift over regex without ever replacing Tier-0 deterministic H4 blocks!).
  3. **`needs_batch_or_long_budget` (binary `0/1`):** grounded directly in real observed `rc in {53, 55}` / `elapsed_s >= 300s` / multi-repo enumeration tasks vs fast `<180s` focused tasks (strictly tagged `has_measured_runtime=True` on real logged runs!).
- Enforce **strict `group_id` (track/task-family) disjointness** across `train (65%) / val (15%) / test (20%)` (`R5` leakage guard!).
- Benchmark **`B0_regex_rules`** (current Tier-0 regex H4 + prompt-length heuristic) on held-out `test` (overall AND `disguised_h4` slice!) right inside the builder to verify genuine headroom!
- Export to `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl` + `track-s254-aletheia-micromodels/m6_harness_oracle/dataset_manifest.json`.

## Verification (`3x -I`)
- Write `track-s254-aletheia-micromodels/m6_harness_oracle/test_build_oracle_corpus.py` (`0` bare `assert`s) testing strict `group_id` disjointness across splits, zero raw `/home/` paths, schema validity, `B0_regex` miss on `disguised_h4`, and deterministic bit-identical rebuilds.
- Run **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!

## Final Receipt (`<= 18 lines`)
Write `scratch/M6A_ORACLE_CORPUS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- `N_total`, split counts (`train/val/test`, strictly group-disjoint), `has_measured_runtime` real-log count, per-lane counts (`5` lanes), `h4_ml_restricted` & `disguised_h4` counts, `needs_batch_or_long_budget` counts.
- `B0_regex_rules` held-out test macro-F1 & `disguised_h4` recall (proving genuine M6b headroom!).
- `3x -I` test count & PASS + SHA-256s of `build_oracle_corpus.py`, `dataset_manifest.json`, and `oracle_corpus.jsonl`.
