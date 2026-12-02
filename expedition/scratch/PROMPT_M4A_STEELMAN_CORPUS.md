# Task: Stage M4a — Build Ground-Truth Law-2/Law-5 Corpus for M4 (`aletheia-steelman-lens`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (pure Python stdlib — ZERO PyTorch), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers yet.

## Speed Discipline (<= 12 turns, < 240s!)
Write ONE batch Python builder script `track-s254-aletheia-micromodels/m4_steelman_lens/build_steelman_corpus.py` (stdlib + sqlite3, `0` bare `assert`s) and run it cleanly.

## Scientific Goal (Law 2 + Law 5 Automated Reflex)
Build a strictly track/portal-grouped dual-head dataset of `(claim_text, evidence_excerpt)` pairs mined from OUR real scientific expedition history:
- **Sources on disk:**
  - `verification/AUDIT_LOG.md` (real `VERIFIED`/`PASS`, `STEELMANNED`/`REPAIRED`, `PARTIAL/FRAGILE`, `FALSIFIED`/`OBSTRUCTED`, `N0`/`N1`/`N2` verdicts & audit entries)
  - `cartography/frontier_portals.md` (`346` portals with scope tags, obstructions, and repairable prototype notes)
  - `cartography/UNLOCK_FRONTIER.md` (verified unlocks vs §4 Law-5 quarantine entries)
  - `verification/reports/*.md` (real council reports distinguishing P0/P1 repairable bugs from genuine structural impossibilities!)
- **Head 1 — Law-2 Fault Diagnosis (`3` classes):**
  - `L2_VERIFIED_SOUND`: claim backed by exact/independent oracle & matching scope.
  - `L2_PROTOTYPE_FRICTION`: failure stems from repairable implementation friction (indexing bug, raw-`X` scaler bug, missing guard, mis-parsed label, over-strong premise, `RC=53` turn cap) — NOT mathematical impossibility!
  - `L2_REAL_OBSTRUCTION`: genuine counterexample, mathematical impossibility, license wall (`DAL-SAL`/`NO LICENSE`), hard physical/memory bound, or falsified hypothesis!
- **Head 2 — Law-5 Scope & Epistemic Integrity (`3` classes):**
  - `L5_SCOPE_HONEST`: honest `N0`/`N1` tag, explicit oracle/sample bounds, caveats stated.
  - `L5_SCOPE_INFLATION`: overclaims global proof from sampled test, hides failed slice/caveat, claims `N1` without prior-art check, or ignores null baseline!
  - `L5_VOCAB_SMUGGLING`: cross-domain claim from shared vocabulary/numerology without exact typed operator map!
- Include **hard controlled perturbations** (taking real `L5_SCOPE_HONEST` entries and generating controlled `L5_SCOPE_INFLATION` / `L5_VOCAB_SMUGGLING` paired contrasts tagged `origin="controlled_contrast"` while keeping `origin="real_expedition"` strictly separated in manifest & evaluation!) so BOTH real-only AND full held-out test slices can be measured honestly!
- Enforce **strict `group_id` (track/portal) disjointness** across `train (65%) / val (15%) / test (20%)` (`R5` leakage guard!).
- Compute naive keyword baseline (`B0_keyword`) F1/AUROC on held-out `test` (both `real_expedition` and `overall`) inside the builder to verify genuine non-trivial headroom for M4b!
- Export to `$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/data/steelman_corpus.jsonl` + `track-s254-aletheia-micromodels/m4_steelman_lens/dataset_manifest.json`.

## Verification (`3x -I`)
- Write `track-s254-aletheia-micromodels/m4_steelman_lens/test_build_steelman_corpus.py` (`0` bare `assert`s) testing strict `group_id` disjointness across splits, schema validity, zero raw `/home/` paths, bit-identical deterministic rebuilds.
- Run **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!

## Final Receipt (`<= 18 lines`)
Write `scratch/M4A_STEELMAN_CORPUS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- `N_total`, split counts (`train/val/test`, strictly group-disjoint), origin breakdown (`real_expedition` vs `controlled_contrast`), and per-class counts for Head 1 (`L2_*`) and Head 2 (`L5_*`).
- Naive keyword baseline macro-F1 on held-out `test` (`real_expedition` & `overall`) proving non-trivial headroom.
- `3x -I` test count & PASS + SHA-256s of `build_steelman_corpus.py`, `dataset_manifest.json`, and `steelman_corpus.jsonl`.
