# Brief: spec-r5-h200-push (`Foundation-0/wc-spec` Round 05 — Live `1x H200` Synthesis: Stage-4 `2,205`-Proof Corpus + `NO grind`/`constructor <;> omega` + `CISPO` + `G10_BBP` + `2048`-tok Riccati -> Push-First `SOP-11b`!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Mission & Scientific Hypothesis (`EXP-WC-SPEC-R05-STAGE4-CISPO-BBP`)
Round 03 (`T3=24/30`, `K=2=53/120`) and Round 04 (`T1=17, T2=9, T4=15, p@4=51/120, union=60/120`) already combine to **`R03 | R04 = 72/120 (60.0%)`** (`@43therean`'s PR `#4`, merged `a2156748`). Now converge ALL FOUR verified breakthroughs into **Round 05 (`google/gemma-4-31B-it`, `1x H200` Modal, `$0` re-download!)** to target **`pass@1 > 50/120`** (beating `DeepSeek-V4.1-Flash` `1`-turn `50/120` apples-to-apples!) and **`K=2` / union `75–85+ / 120` (`>62–70%`)**:
1. **Stage-4 Zero-Leak Verified Corpus (`wc-spec-scale-cache:/corpus_stage4/`, `$HOME/Projects/expedition/scratch/CORPUS_STAGE4_RECEIPT.md`):** `2,205` 100% live-Lean-4.36.0-verified examples (`1,005` clean full-context Stage-3 base + `480` `T2` Gold [`98` `QRat`, `6/6` nonlinear subfamilies] + `292` `T3` Gold [`6/6` Riccati/alg/mat/Had/lat] + `428` `K=2` repairs [`<=2048` tok, `79` `QRat` + `37` Riccati]), `0` Mathlib, `0` `Classical.choice`, `0` exact/AST/13-gram overlap vs `120` eval (`fp=5cf85359603e9b0c...`).
2. **`EXP-P393-P395` (`R2 PASS`) Zero-Choice Lean 4.36.0 Prompt Rule:** Explicitly enforce in BOTH system prompt AND `K=2` repair prompt: **NEVER use `grind`** (`100%` `Classical.choice` leak!) and for conjunctive goals `P ∧ Q` use **`constructor <;> omega`** (clears `6/6` `omega ∧`-leaks to zero-choice!), alongside `P382` `graph_init_guard`, `P385` zero-escape `moduleData`, and `P390` anti-doom guard!
3. **`EXP-P400` (`R2 PASS`) `G10_BBP` (`bbp_early_stop.py`) Live Telemetry on SFT LoRA Checkpoints:** Log live BBP supercritical signal-fraction telemetry across balanced `T1–T4` `GaugeWhitenedActGRA` SFT checkpoints (fixing R04's `T3` undertraining while preventing R03's `149`-step overfitting; `allow_tf32=False` `G8`; `2048`-tok Riccati prompt window; target `G5 > 50 GB` free VRAM!).
4. **`EXP-P396` (`R2 PASS`) `CISPO` (`cispo_objective.py`, detached clipped importance weight `clip(r, 1-a, 1+b)`, `C_max = 0.80 < 1`, `T = 0.7`, KL/entropy floor telemetry) Replacing Collapsing `GRPO`:** Directly test live on `Gemma-4-31B-it` whether `CISPO` eliminates Round 03's `G6 HALT_GOODHART` (`ent=0.0` at step 3) and yields genuine post-SFT gain on `120` unseen Lean 4.36.0 problems!

## Execution Plan (`Foundation-0/wc-spec/experiments/round_05_stage4_cispo_bbp/`)
1. **Sync & Inspect (`<=120L` slices via `rg -n`):**
   - Verify `isPrivate == true` on `Foundation-0/wc-spec`.
   - Use isolated clone `$HOME/.cache/aletheia-snaps/wc_spec_r05/wc-spec` (`git clone` from GitHub `origin`, latest `main` including `@43therean`'s PR `#4` & `convergence_wave_p393_p400/`!) so zero workspace collisions. NEVER modify `experiments/round_01..04/`!
   - Inspect `experiments/round_04_t2_recovery/` Modal runner, `verify.py`, `cispo_objective.py`, `bbp_early_stop.py`, and `CORPUS_STAGE4_RECEIPT.md`.
2. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked BEFORE Modal launch!):**
   Define explicit kill gates (`G1..G10`):
   - `G1` Zero-escape (`100%` `P385` + `#print axioms` `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler` + `0` Mathlib on EVERY solved proof!).
   - `G2` Zero-leak corpus manifest verification (`0` overlap vs `fp=5cf85359603e9b0c...`).
   - `G3` Local↔Modal `100%` Lean 4.36.0 parity on all `120` unseen problems (replay EVERY claimed Modal proof locally on Lean 4.36.0 + `leanchecker`!).
   - `G4` SFT vs R04 retention + `T3` recovery (`T3` restored near R03's `24/30` while preserving R04's `T2`/`T4` gains!).
   - `G5` VRAM headroom (`> 50.0 GB` free peak on `141 GB` H200 via `GaugeWhitenedActGRA` + `expandable_segments:True` + clean teardown).
   - `G6` `CISPO` anti-collapse gate (`ent > 0.05` throughout ALL online RL steps — `0` `HALT_GOODHART` collapses; fail-closed if `ent <= 0.05`!).
   - `G7` `2048`-tok Riccati prompt fidelity (`0` Riccati truncations!).
   - `G8` `allow_tf32=False` precision discipline.
   - `G9` Primary efficacy gate (`pass@1 > 44/120` [stretch `> 50/120` beating `DeepSeek-V4.1-Flash` `1`-turn apples-to-apples!], `pass@4 > 55/120`, `K=2` / union `> 65/120` [stretch `>= 75/120`]!).
   - `G10` `G10_BBP` live LoRA spectral telemetry logged cleanly + honest paired McNemar vs R03 & R04 (using `@43therean`'s paired methodology!).
3. **Local CPU Preflight FIRST (`0` local GPU!):**
   - Build Modal runner + standalone offline `verify.py` + `test_round5.py` (strict JSON `type(x) is int`, `-0.0` guard, `0` bare `assert`s, `r4=2/2`, `>=20` R5 negative controls, full table & prose parity, `3x -I -B` bit-identical, single-thread BLAS, RSS/wall to `stderr`).
   - Run `--cpu-selftest` locally (verifying `CISPO` step, `G10_BBP` hook, `NO grind`/`constructor <;> omega` prompt builder, `2048`-tok formatting, `P385`/`P390` guards) before touching Modal!
4. **Single Clean Modal `1x H200` Run (Hard Cost Cap: `$7.50` / `<=95 min`!):**
   - Mount `wc-spec-scale-cache` (already holds `google/gemma-4-31B-it` + `/corpus_stage4/` — `$0` download!) + `wc-spec-hf-uv-cache`.
   - Save checkpoints under `/stage3_runs/round_05_stage4_cispo_bbp/` on the volume (never commit weights to git!).
   - Run balanced `T1–T4` `GaugeWhitenedActGRA` SFT (`<=120` steps with validation/BBP checkpoints — avoid R03 `149`-step overfitting AND R04 `T3` undertraining!) -> **CISPO** (`C_max=0.80`, `T=0.7`, live Lean verifier rewards) -> full `120`-problem unseen evaluation (`pass@1`, `pass@4`, `K=2` REPL with `constructor <;> omega` & `NO grind` repair guidance, union `p@4 | K=2`) -> save immutable `modal_raw.json` & download cleanly!
5. **Local `120/120` Lean 4.36.0 Verification Parity + Fast Hygiene -> PUSH STRAIGHT TO `Foundation-0/wc-spec` `main` (`SOP-11b` Push-First!):**
   - Replay ALL solved proofs locally on Lean 4.36.0 (`0` Mathlib, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`, `P385` zero-escape!).
   - Run paired McNemar vs R03 & R04 (explicitly qualifying `1`-turn `pass@1` vs `DeepSeek-V4.1-Flash` `1`-turn `50/120` AND `2`-turn `K=2` separately — Law 4 honesty!).
   - Write `{PREREGISTRATION.md, REPORT.md, results.json, modal_raw.json, verify.py, test_round5.py, modal_round5_h200.py}` tagged `[PRE-AUDIT / TEAM-OPEN]`, update `experiments/INDEX.md` & `README.md`.
   - Verify `3x -I -B`, `aletheia mutate --max-mutants 0` (`100%` target on `verify.py`), `audit-check --safety-scan --include-host-hygiene --prereg-check` (`0` findings, `WEIGHTS=0`, `PYCACHE=0`), `0` diff on `round_01..04/`, `scripts/check_submission_readiness.py` PASS.
   - `git pull --rebase` & standalone `git push origin main` (per SOP-20), post crisp 5–8 line link-only comment on `Foundation-0/wc-spec#1` mentioning `@43therean`, delete temp clone (`SNAP_GONE=1`), and write `$HOME/Projects/expedition/scratch/WC_SPEC_R05_RECEIPT.md`.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, exact `pass@1`/`pass@4`/`K=2`/union scores + by-tier `T1..T4`, `CISPO` entropy & `G10_BBP` summary, Modal USD, commit SHA, `mutate` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
