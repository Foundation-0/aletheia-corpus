# Frontier Vertical Breakthrough V4 — Attacking Genuinely OPEN Conjectures in `google-deepmind/formal-conjectures` (GPT-6.3-Astra xhigh)

You are acting as a frontier pure mathematician and computational proof discoverer. Your mission is **genuine mathematical discovery**: find and rigorously prove (or disprove via an exact verified counterexample, or establish a sharp new structural theorem / quantitative record improvement on) one or more **genuinely OPEN, unsolved mathematical conjectures** from `google-deepmind/formal-conjectures`!

## Strict Prior-Art & Novelty Gate (ZERO Duplicate Solves!)
Before committing to ANY conjecture, you MUST verify it is genuinely OPEN and NOT already solved in literature or pending PRs:
1. Shallow-clone `google-deepmind/formal-conjectures` into `/tmp/fc_v4_src` (or query via `gh api` / `git clone --depth 1 https://github.com/google-deepmind/formal-conjectures.git /tmp/fc_v4_src`).
2. Also inspect `https://github.com/1337isnot1337/solved-conjectures` (`gh api repos/1337isnot1337/solved-conjectures/git/trees/main?recursive=1` or shallow clone) AND check open PRs in `google-deepmind/formal-conjectures` (`gh pr list --repo google-deepmind/formal-conjectures --state open --limit 100`) AND our own recent solved studies in `/tmp/math0-conjectures-lean4-pr/studies/formal-conjectures-lean4` so you DO NOT duplicate anything already solved!
3. Filter specifically for conjectures tagged `open` (`category research open`) in `google-deepmind/formal-conjectures` across **combinatorics, extremal graph theory, discrete geometry, elementary/analytic number theory, or algebra** where exact computation + structural insight can uncover:
   - **Outcome A (Gold):** A genuinely **new exact counterexample** disproving an open conjecture (or disproving a strengthened variant / open sub-case listed in the file!), verified by 2 independent zero-shared-code exact integer/rational/algebraic checkers (`int`/`fractions.Fraction`/`SymPy`), OR
   - **Outcome B (Gold):** A genuinely **new complete proof** of an open conjecture (or an open finite/parametric/asymptotic theorem listed as `sorry` in `formal-conjectures`), verified symbolically and computationally across all boundary/base cases, OR
   - **Outcome C (Silver-Plus):** A **sharp new quantitative record or structural obstruction** strictly improving the best known bound / threshold in the literature (with exact explicit witness and independent exact-$\mathbb{Q}$/integer verification).

## Execution Strategy (Max Depth in <= 28 Minutes!)
1. **Rapid Triage (First 4 Minutes):** Scan 15–30 `category research open` files in `/tmp/fc_v4_src/FormalConjectures/` (preferring clean, self-contained statements in `ErdosProblems/`, `OpenProblems/`, `DiscreteGeometry/`, `GraphTheory/`, `NumberTheory/`). Pick the **2–3 highest-leverage candidates** where structural mathematics + fast exact C++/Python computational probing can test hypotheses rapidly.
2. **Deep Attack (`xhigh` Proof & Counterexample Discovery):**
   - Write fast C++ (`g++ -O3`) or Python exact probes to explore extremal structures, small/medium counterexamples, algebraic obstructions, SAT/ILP/exact rational LP witnesses, or inductive invariants.
   - Check EVERY candidate counterexample or proof step with extreme adversarial skepticism! Verify the **EXACT Lean statement** in `FormalConjectures/.../*.lean` word-for-word (edge cases like $n=0, 1$, strict `<` vs `<=`, `Finset` vs `Set`, `ℕ` vs `ℤ`, `Real` vs `ℚ` — NEVER get tripped up by a misread quantifier or degenerate edge case!).
   - Run an independent, **zero-shared-code exact verification script** (`verify_conjecture_result.py`, zero floats, exact `int`/`Fraction`/`SymPy`) confirming every counterexample witness or finite base-case / algebraic identity!
3. **Formalization Blueprint & Exact Lean 4 Draft:**
   - Copy the exact upstream `.lean` statement verbatim into `deliverable/LEAN4_BLUEPRINT.md` (with exact upstream file path and commit SHA!).
   - Provide the complete, line-by-line mathematical proof AND a clean Lean 4 / Mathlib proof skeleton (every lemma statement, witness encoding, and tactic strategy ready for an independent Round 2 peer to compile with `lake build` and `leanchecker --fresh`!).
   - **DO NOT run `lake build` inside this worker** unless trivial/fast without competing with other tasks; focus 100% of your genius on the **mathematical breakthrough, exact witness/proof correctness, and exact Lean 4 blueprint**!

## Strict Epistemic Honesty (Laws 3 & 4)
- NEVER claim to have solved a conjecture if any step has a gap, unproven heuristic, or unverified edge case! Label status strictly: `PROVED`, `DISPROVED_EXACT_COUNTEREXAMPLE`, `NEW_QUANTITATIVE_RECORD`, or `PARTIAL_OBSTRUCTION`.
- Double-check literature & Erdős Problems database comments embedded in the `.lean` file so you know whether a sub-case or bound is truly new vs classical!
- Clean up `/tmp/fc_v4_src` before exiting (or leave deliverable 100% self-contained without referencing `/tmp/`).

## Workspace & Deliverables
Write all code, certificates, witnesses, and proofs under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/deliverable/`
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`).
- Deliver:
  1. `triage_log.md` (which open conjectures were screened, why selected, confirmation of zero duplicate PRs),
  2. Exact discovery/search code + `verify_conjecture_result.py` (zero-shared-code exact integer/rational verifier, zero floats),
  3. `PROOF_AND_THEOREM.md` (complete rigorous mathematical proof or counterexample derivation),
  4. `LEAN4_BLUEPRINT.md` (exact upstream file path, commit SHA, verbatim Lean statement, complete Lean 4 proof architecture),
  5. `run_all.py` (deterministic exact verification in `<= 60s`, zero `__pycache__`),
  6. `FINDINGS.md` (`<= 40` lines: exact problem IDs, upstream commit SHA, status, exact theorem/counterexample witness, verification summary, scope/novelty caveats, `SHA256SUMS` count) + `README.md` (zero internal IDs, zero `/home/` paths, zero em-dashes `—`) + `SHA256SUMS`.
