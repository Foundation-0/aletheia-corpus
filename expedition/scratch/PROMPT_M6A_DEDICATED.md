# Task: Dedicated Single-Purpose M6a Corpus Builder — `aletheia-harness-oracle` (<= 10 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (pure Python stdlib — ZERO PyTorch), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers.

## Steps (<= 10 turns — fast single-script execution!)
1. Inspect `track-s254-aletheia-micromodels/m6_harness_oracle/` in ONE command (reuse any existing `build_oracle_corpus.py` if present!).
2. Build `track-s254-aletheia-micromodels/m6_harness_oracle/build_oracle_corpus.py` (stdlib only, `0` bare `assert`s) mining:
   - `$HOME/Projects/expedition/scratch/PROMPT_*.md`, `BRIEF_*.md` + matching `scratch/*.log` / `transcript.jsonl` `[ext_worker_run]` actual `rc`, `elapsed_s`, `rc=53/55` outcomes (`has_measured_runtime=True`)
   - `cartography/EXPERIMENTATION_QUEUE.md`, `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`
   - `$HOME/.gemini/config/plugins/aletheia-research/hooks/hygiene_policy.json` (Tier-0 H4 keyword patterns — generating both standard AND controlled `disguised_h4` paraphrased contrasts!)
   Scrub ALL raw `/home/` paths, secrets, and specific external vendor/product names into canonical lane tokens!
   Emit 3 targets:
   - `task_lane` (`5` classes): `LANE_ML_QUANT_INFERENCE`, `LANE_FORMAL_LEAN_MATH`, `LANE_SYSTEMS_UI_HOOKS`, `LANE_EXCAVATION_RESEARCH`, `LANE_UPSTREAM_PR_OPS`
   - `h4_ml_restricted` (`0/1`, with explicit `disguised_h4` slice!)
   - `needs_batch_or_long_budget` (`0/1`, grounded in observed `rc in {53, 55}` or `elapsed >= 300s` or multi-target tasks)
   Enforce strict `group_id` disjointness across `train (65%) / val (15%) / test (20%)`, compute `B0_regex_rules` held-out test macro-F1 & `disguised_h4` recall, and export to `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl` + `track-s254-aletheia-micromodels/m6_harness_oracle/dataset_manifest.json`!
3. Write `track-s254-aletheia-micromodels/m6_harness_oracle/test_build_oracle_corpus.py` (`0` bare `assert`s) verifying strict `group_id` disjointness, zero raw `/home/` paths, `B0_regex` miss on `disguised_h4`, deterministic bit-identical rebuild, and run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) — ALL PASS!
4. Write `<= 15 line` receipt `scratch/M6A_ORACLE_CORPUS_RECEIPT.md` (`N_total`, split counts, `has_measured_runtime` count, per-lane & `disguised_h4` counts, `B0_regex_rules` held-out macro-F1 & `disguised_h4` recall, `3x -I` PASS, SHA-256s).
