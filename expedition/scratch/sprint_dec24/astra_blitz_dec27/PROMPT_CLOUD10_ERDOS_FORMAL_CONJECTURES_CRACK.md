# Codex Cloud Frontier Strike #10: Live Open-Problem Disproof / Exact Proof / Strict Record on `erdosproblems.com` & `google-deepmind/formal-conjectures`

## Mission
Use your full mathematical depth, live web access, fast compiled C++ (`g++ -O3 -march=native -pthread`), exact Python (`int`, `fractions.Fraction`), and `Lean 4.37.1` (`import Init` ONLY) to find at least ONE **GENUINE NEW DISPROOF, COMPLETE ELEMENTARY PROOF, OR STRICT NEW RECORD/TIGHTENING** on an **ACTUALLY OPEN** problem from `erdosproblems.com` or `google-deepmind/formal-conjectures` (verified open as of Dec 27, 2026!).

## Step 1: Live Open-Status Audit (CRITICAL — Zero Already-Solved Rediscoveries!)
1. Query live `erdosproblems.com` (open problems index / recent comments) AND `github.com/google-deepmind/formal-conjectures` (open `sorry` conjectures, checking recent commits & open PRs through Dec 2026 so you NEVER attack something already solved!).
2. Triage 10–15 genuinely OPEN problems where one of these three surgical attack modes has real teeth:
   - **Mode A (Finite Counterexample / Disproof):** Combinatorial number theory, covering systems, divisor/totient/unit-fraction/Egyptian-fraction inequalities, Sidon/$B_h$/sum-free/additive-basis finite configurations, graph Ramsey/Turán/chromatic/list-coloring/hypergraph extremal claims, or small-parameter edge cases missed by asymptotic heuristics.
   - **Mode B (Complete Elementary Proof of an Open Problem or Open Special Case):** Algebraic/combinatorial/modular/double-counting/probabilistic-method-derandomized proof that closes an open problem or an explicit open sub-conjecture / threshold.
   - **Mode C (Strict New Extremal Bound / Record Tightening):** Strictly improving the best-known finite bound, explicit extremal witness, or exact threshold for an open Erdős problem (checked live against the problem's comment thread & literature!).

## Step 2: Fast C++ (`g++ -O3`) & Exact Proof Execution
Pick your top 2–3 highest-EV open targets and attack them seriously:
- Write fast compiled C++ (`g++ -O3 -pthread`) engines (bitboard backtracking, SAT/DPLL/CDCL or exact meet-in-the-middle, modular sieving, algebraic constructions, exact integer/rational verification).
- Keep a strict time budget per candidate: if candidate #1 resists after 6–8 minutes and reveals a structural reason why, record the obstruction and immediately pivot to candidate #2 / #3 until you strike gold!

## Step 3: Rigorous Prior-Art & Zero-Shared-Code Verification
Before claiming ANY breakthrough (`N2` / `N1`):
1. Re-check the exact problem statement word-for-word on `erdosproblems.com` / `formal-conjectures` (watch out for subtle quantifier edge cases: "for all sufficiently large $n$", strict vs non-strict inequality, distinct vs non-distinct elements, $n \ge 1$ vs $n \ge 2$!). NEVER claim a trivial quantifier loophole as a disproof of the intended conjecture!
2. Search live web/arXiv/comments for the exact problem number + key terms to confirm nobody already published this exact result!
3. Independently verify the witness/proof with **TWO zero-shared-code exact oracles** (`int` / `fractions.Fraction`).
4. Formalize the complete proof / disproof / exact witness in **`Lean 4.37.1` (`import Init` ONLY, 0 `sorry`, 0 `axiom`)** and compile-verify it cleanly in-session!

## Step 4: `SOP-27` Recursive Why-Peel
Peel *why* the counterexample or proof works down to certified structural bedrock, and identify any sibling open problems on `erdosproblems.com` / `formal-conjectures` that immediately fall to the same bare operator!

## Required Output Format (Emit EVERYTHING in Final Markdown!)
1. **Headline Verdict & Novelty Tag (`N2` / `N1` / `N0`)**: Exact problem ID + URL + verbatim statement checked live on Dec 27, 2026 + exact status (DISPROVED / PROVED / NEW STRICT RECORD / PARTIAL BOUND).
2. **Full Prior-Art Check**: Exact evidence confirming the problem/bound was open on Dec 27, 2026 and checking every quantifier carefully.
3. **Exact Mathematical Proof or Verbatim Counterexample/Witness** (with exact dual-oracle verification output).
4. **Complete Verified `Lean 4.37.1` Source (`import Init` only)** + compiler exit status & `#print axioms`.
5. **Complete Reproducible C++ / Python Search & Verification Source**.
6. **`SOP-27` Why-Peel & Sibling Open Targets** (exact list of next problems unlocked by this method).
