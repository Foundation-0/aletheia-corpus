# Worker Brief: `pure-init-tomo` (`EXP-PURE-INIT-AXIOM-TOMOGRAPHY`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Work strictly inside `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (DO NOT run `git` write operations inside `$HOME/Projects/wc-spec` or `$HOME/Projects/wc-opti` — other workers are actively running Round 05 there; READ-ONLY inspection of `$HOME/Projects/wc-spec/round_01..04/` is encouraged!). Zero local GPU usage (`0` CUDA; pure CPU + local Lean 4.36.0 + `leanchecker --fresh`).

## Scientific Mandate (Laws 2, 3, 4, 5 — Live Kernel Tomography + Zero-LLM Proof Rescue)
In `EXP-P393-P395-CGLS-GRIND-EXACT`, live Lean 4.36.0 tomography uncovered two massive Pure-`Init` hazards:
- `grind` leaks `Classical.choice` `100% (25/25)`.
- Bare `omega` on conjunctive goals leaks `Classical.choice` `50% (6/12)`, while `constructor <;> omega` clears `6/6 = 100%`.

Now build the **complete Lean 4.36.0 Pure-`Init` Choice-Leak Tomography Table**, a **deterministic zero-LLM Choice-Eliminator (`TAU`-ladder rewriter inspired by `P393` Sakana AutoDiscoLS + `P394` independent kernel verification)**, and test it LIVE on real `wc-spec` Rounds 01–04 proof logs (READ-ONLY) AND audited MIT skeletons from `P395` (`lluiseriksson`, STRICTLY verifying `license == MIT` — ZERO `license:null` repos!).

## Exact Work Packages (All Claims Verified Live in Lean 4.36.0 + `leanchecker --fresh`!)
1. **Arm A — Exhaustive Live Lean 4.36.0 Choice-Leak Tomography (`src/axiom_tomography.py`):**
   - Run `>=150` real, distinct Lean 4.36.0 probes across `>=15` tactic & term families (`omega` on `∧`/`∨`/`↔`/`¬`/`∃`/`if-then-else`/`Int.ediv`/`Nat.div`/`abs`, `grind`, `decide`, `native_decide` [flagging `Lean.ofReduceBool` / `Lean.trustCompiler`!], `simp` / `simp only`, `split`, `by_cases` vs `Decidable.em`, `rcases`/`obtain`, `exfalso`, `List.filter`, `Array`, `Rat`/custom `QRat` arithmetic, `Fin`, `Prod`/`Sigma`).
   - Record exact live `#print axioms` + `leanchecker --fresh` exit code for EVERY probe into `data/axiom_tomography_matrix.json`.
   - Include domain-valid R5 adversarial controls (e.g. a probe that *genuinely* uses `Classical.choice` and a probe using `native_decide` that MUST be caught & rejected!).
2. **Arm B — Deterministic Zero-LLM `TAU`-Ladder Pure-`Init` Choice-Eliminator (`src/pure_init_rewriter.py`):**
   - Implement a deterministic, syntax-safe rewrite ladder (ordered `TAU` stages, zero LLM calls!) that takes a Lean 4.36.0 proof compiling with `RC=0` but failing the Pure-`Init` axiom gate (`Classical.choice` / `Lean.ofReduceBool`), applies targeted rewrites:
     - `T1`: `omega` on conjunctive/biconditional/disjunctive goals -> `constructor <;> omega` / `refine ⟨?_, ?_⟩ <;> omega` / explicit `Decidable` case splits
     - `T2`: `by_cases h : P` -> `if h : P then ... else ...` / `match inferInstanceAs (Decidable P) with | isTrue h => ... | isFalse h => ...`
     - `T3`: `grind` on linear/boolean/finite goals -> `decide`, `constructor <;> omega`, `simp only [...] <;> omega`
     - `T4`: `simp` (which pulls `Classical.propDecidable` or `eq_iff_iff`) -> minimal `simp only [...]` + `decide` / `omega`
     - `T5`: `native_decide` -> `decide` (when decidable within kernel fuel)
   - Verify every candidate rewrite with **live Lean 4.36.0 + `#print axioms` + `leanchecker --fresh`** (strict statement preservation check: exact AST/string equality of theorem signature so the rewriter can NEVER silently alter the goal!).
   - **LIVE REAL-DATA BENCHMARK:**
     1. Scan `$HOME/Projects/wc-spec/round_01..04/` (READ-ONLY!) for ANY compiling proofs that failed solely due to `Classical.choice` / forbidden axioms — measure exact rescue rate on real competition attempts! (Report honest `0` if none had choice-only failures, and test on an independent held-out 60-theorem synthetic+real choice-infected benchmark covering all 15 hazard families!)
     2. Audit a small curated sample (`<=15` self-contained Pure-`Init`-compatible lemmas) from local `P395` MIT repos if cached (or inspect `$HOME/Projects/expedition/scratch/PORTAL_393_395_REPORT.md` READ-ONLY for verified MIT repo list — NEVER touch any `license:null` repo, zero network scrape spam!) to measure Pure-`Init` conversion yield for `wc-spec` Round 06 Stage-5 fuel.
3. **Arm C — Pure-`Init` Lean 4.36.0 Formalization (`lean/PureInitTomo.lean` + `lean/VerifyAxioms.lean`):**
   - Zero Mathlib, zero `Classical.choice`, zero `sorry`, `leanchecker --fresh RC=0`, `#print axioms ⊆ {propext, Quot.sound}`.
   - Prove `>=70` exact Pure-`Init` theorems covering:
     1. Constructive `Decidable` closure algebra (`∧`, `∨`, `¬`, `→`, `↔`, bounded `∀ i < n`, bounded `∃ i < n`, decidable equality/order on `Nat`/`Int`/`QRat`, constructive `if-then-else` elimination without `Classical.propDecidable`).
     2. `TAU`-ladder termination, monotone rank decrease, and **Statement-Invariance Soundness** (a rewrite preserving signature and passing kernel check preserves exact theorem validity).
     3. Exact arithmetic decidability lemmas directly reusable as `wc-spec` Round 06 Pure-`Init` prelude/fuel (`Nat.div`/`Int.ediv`, `abs`, `min`/`max`, `QRat` trichotomy, bounded sum inequalities).
4. **Arm D — Verification & Packaging:**
   - Full test suite `tests/test_pure_init_tomo.py` running `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), `aletheia mutate` (`100%` kill rate!), `aletheia audit-check <dir> --safety-scan --lean-audit` (`0` findings, `0` host paths, `0` secrets).
   - Write concise `STUDY_REPORT.md` + `STAGE1_VERDICT.json` (with exact SHAs, real live probe counts, honest rescue yield, and exact `wc-spec` Round 06 drop-in integration hook!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: study path, live probe count + top choice-leak discoveries, rewriter rescue rates (held-out + real `wc-spec` scan), Lean theorem count + `leanchecker --fresh RC=0`, `3x -I` + `mutate` kill %, `audit-check` findings, and report SHA-256. End your final turn with `post_message` + `swarm_wait`.
