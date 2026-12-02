# Task: Stage M5a — Build Pure-`Init` Lean 4 Goal-Difficulty & Tactic-Family Corpus for M5 (`aletheia-lean-triage`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (pure Python stdlib — ZERO PyTorch, ZERO model weight loads), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers yet.

## Speed Discipline (<= 12 turns, < 240s!)
Write ONE batch Python builder script `track-s254-aletheia-micromodels/m5_lean_triage/build_lean_corpus.py` (stdlib only, `0` bare `assert`s) and run it cleanly.

## Scientific Goal (Pre-Prover Goal-Difficulty Router for Local `aletheia-prover-0.5b`)
Mine ALL verified `.lean` files across `$HOME/Projects/expedition/track-*` (and any `publish/` Lean suites + `track-s95-aletheia-specialist-foundry/` `prover_eval*` / tactic eval JSONLs!) to build a **strictly track/file-grouped** Lean 4 theorem dataset (`train 65% / val 15% / test 20%`, ZERO file or track overlap across splits!):
1. Parse every `theorem` / `lemma` declaration with its **statement/goal signature ONLY** (STRICT anti-leakage: strip the proof body `:= by ...` / `:= ...` BEFORE extracting input features! Never leak proof tokens into the goal input!).
2. Extract ground-truth labels strictly from the stripped proof body (and `s95` prover eval pass/fail records where available!):
   - **Target 1 — `proof_tier` (`3` classes):**
     - `TIER_TRIVIAL_1LINE` (`1` tactic line / term proof: `rfl`, `decide`, `omega`, `simp`, `exact`, `trivial` — prime target for 1-shot `aletheia-prover-0.5b`!)
     - `TIER_MEDIUM_MULTI` (`2–6` tactic lines, direct local proof without new helper lemmas)
     - `TIER_HARD_STRUCTURAL` (`>=7` tactic lines or induction/cases/calc/structured multi-step proof — escalate to frontier!)
   - **Target 2 — `tactic_family` (`6` classes):** `TF_DECIDE_RFL`, `TF_OMEGA_ARITH`, `TF_SIMP_RW`, `TF_EXACT_APPLY`, `TF_INDUCTION_CASES`, `TF_TERM_OR_OTHER`.
   - **Target 3 — `proof_lines_log1p`** (regression target for proof length/depth!).
   - Also compute compact **goal-only structural features** (quantifier count `∀`/`∃`, binders, arrow depth `->`, arithmetic ops `+`/`*`/`≤`/`<`, equality `=`, Fin/Nat/Int/Rat/Prop types, goal char/token length, hypothesis count) so we can benchmark **`B0_length_heur`** (simple goal-length / symbol heuristic null!) right inside the builder on held-out `test`!
3. Exclude any file containing `sorry` or `admit` from verified training labels (log skipped count in manifest!).
4. Export to `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl` + `track-s254-aletheia-micromodels/m5_lean_triage/dataset_manifest.json`!

## Verification (`3x -I`)
- Write `track-s254-aletheia-micromodels/m5_lean_triage/test_build_lean_corpus.py` (`0` bare `assert`s) testing:
  - Strict `track_group` & `file` disjointness across `train`/`val`/`test` (`R5` leakage guard)
  - **R5 Anti-Leakage Check:** Proof-body keywords (`by omega`, `by decide`, `:= by`) do NOT appear inside the extracted `goal_text` field!
  - Deterministic bit-identical rebuild + zero raw `/home/` paths.
- Run **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!

## Final Receipt (`<= 18 lines`)
Write `scratch/M5A_LEAN_CORPUS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- `N_theorems`, `N_files`, `N_track_groups`, split counts (`train/val/test`, strictly track-disjoint), skipped `sorry`/unparsed count.
- Per-class counts for `proof_tier` (`3` classes) & `tactic_family` (`6` classes).
- `B0_length_heur` held-out test macro-F1 on `proof_tier` & `tactic_family` (proving genuine M5b headroom!).
- `3x -I` test count & PASS + SHA-256s of `build_lean_corpus.py`, `dataset_manifest.json`, and `lean_triage_corpus.jsonl`.
