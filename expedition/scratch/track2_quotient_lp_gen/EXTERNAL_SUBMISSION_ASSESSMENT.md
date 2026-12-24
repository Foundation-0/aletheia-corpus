# External submission assessment

**Verdict: HOLD on every outside repository. GO on `Foundation-0/quotient-lp-bounds`. REFRAME for `mathlib4`.** The mathematics is a short combination of known tools. The new part is the combined statement with its Lean proof. No outside PR or issue was opened.

## Novelty tag

| Part | Tag | Reason |
|---|---|---|
| Potential or negative cycle on a finite graph | `N0` | Classical, and already in Lean 4 elsewhere |
| Extra graph copies to count negative edges, or a product with an automaton | `N0` | Standard construction |
| Concrete system, quotient, run counter and corrected bound in one theorem, with `L = 0` recovering the earlier theorem | `N1` | No match found. The proof is a routine combination |
| Lean proof of the counter version, the `(L + 1) * \|V\|` cycle bound and its tight family | `N1` | No match found in the searches below |
| Anything at `N2` | none | No step would surprise a specialist |

"No match found" describes these searches only. It is not proof of absence.

## Prior art

"Read" means the relevant passages were read in the full text on 2026-12-23, not the whole paper.

| Source | Checked how | Overlap |
|---|---|---|
| Karp 1978, Discrete Math. 23 | Read (scan) | Without negative cycles, least-weight walks have fewer than `n` edges. This is our `shorten` step |
| arXiv 2511.08551, Lemma 5.5 | Read | Uses `k + 1` graph copies for walks with at most `k` negative edges in total. Ours resets the count after a nonnegative edge |
| arXiv 2511.12714 | Read | Negative-hop distances and potentials. Same total count, no reset |
| Philippe, Essick, Dullerud, Jungers, arXiv 1503.06984, Theorem 2.3 | Read | Closest in idea. Stability under an automaton constraint holds exactly when one norm per automaton node exists. It is the multiplicative relative of one potential per class and counter |
| Ahmadi, Jungers, Parrilo, Roozbehani, arXiv 1111.3427 | Read | Path-complete Lyapunov functions. Constrained switching is left as future work |
| Jenkinson survey, arXiv 1712.02307 | Read | Sub-actions are the potentials of ergodic optimization, and maximum cycle mean appears as the finite case |
| Barrett, Jacob, Marathe, SIAM J. Comput. 30 (2000) | Abstract only, full text not obtained | Shortest paths whose labels form a word of a regular language. Bounded runs are a regular language |
| Howard policy iteration | Search summaries only | Computes cycle means and potentials. An algorithm for the same objects |
| Pommerening et al., AAAI 2015 | Abstract only | Potential heuristics and signed cost partitions in planning |
| Bousch | Not read | Cited through the survey only |

## Formal libraries

| Library | Finding |
|---|---|
| `mathlib4` | A local copy (`fc4f59e5`, 2026-11-16) has cone versions of Farkas' lemma and `Quiver.Path.weight`. A text search found no Bellman–Ford, negative-cycle or feasible-potential result. GitHub code search for `BellmanFord` also gave 0 |
| `elazarg/multitubes` (`c754d1a86f`) | `worstDirectedResidualAtMost_iff_closedWalk_le`: a potential exists exactly when all closed walks obey the mean bound. This is the single-graph duality in Lean 4 over the reals |
| `mbrcic/algodesign` (`5aacff036f`) | Lean Bellman–Ford with negative-cycle output |
| `Arthur742Ramos/rochet-cyclic-monotonicity-lean` | Potentials from the absence of negative cycles, for Rochet's theorem |
| `cslib-community/cslib-frontier` | Bellman–Ford with worked examples. Only the test file was read |
| Isabelle AFP, `Monad_Memo_DP` | Bellman–Ford correctness and `detects_cycle` |
| Dvořák and Kolmogorov, arXiv 2409.08119 | Farkas and strong duality in Lean 4, outside Mathlib |
| `openai/math` | One code search, no relevant hit in the first 12 of 19 results. Not a full check |
| `teorth`, `anthropics/crypto-notes` | Not checked in this pass |

## Recommendation by target

| Target | Verdict | Reason |
|---|---|---|
| `Foundation-0/quotient-lp-bounds` | **GO** | Extends a theorem the repository already relies on |
| `leanprover-community/mathlib4` | **HOLD, then REFRAME** | The full package is too specific and defines its own graph type. A small general lemma could fit |
| `1337isnot1337/solved-conjectures` | **HOLD (not eligible)** | Its `AGENTS.md` accepts only statements still open in the literature and rules out formalizing known results |
| `Foundation-0/math0` | **HOLD** | A link is enough. A copy would need separate upkeep |
| `cslib-community/cslib-frontier` | **HOLD** | It already has Bellman–Ford. Its contribution rules were not read |

## Outline for a `mathlib4` lemma, if approved

1. **Statement.** For a finite quiver with weights in a linearly ordered additive commutative group, a function `φ` with `φ b <= φ a + w e` on every arrow `e : a ⟶ b` exists if and only if every closed path has nonnegative weight.
2. **Home.** Next to `Mathlib/Combinatorics/Quiver/Path/Weight.lean`, using `Quiver.Path.addWeight`.
3. **Work needed.** A fresh proof in Mathlib style. The present code uses core Lean only and its own `Edge` type, so it cannot be moved as is.
4. **Before filing.** Ask on the Lean Zulip whether it is wanted, and contact the `multitubes` author, whose version came first. PR 45035 on simple path length bounds is open and touches the same area.
5. **Leave out.** The counter, the composition theorem and the worked examples.

To proceed, reply **"reframe"**. That approves drafting this lemma. Filing it would still be a separate decision.
