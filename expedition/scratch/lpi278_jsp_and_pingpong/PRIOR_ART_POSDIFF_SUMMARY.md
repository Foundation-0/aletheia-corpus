# Prior-art summary: positive-part differences / Erdos #539 (audit date 2026-12-21)
Scope caveat: erdosproblems.com/539 returned HTTP 403, GR99 (JSTOR) and HLP08 were not readable. Their content is taken second-hand from arXiv 2607.09474 and Zenodo 23481037, which I did read.

**Status of #539 in literature:** classical bounds sqrt(n) << h(n) << n^(2/3) (ES83 lower; Freiman-Lev construction via GR99 upper). Since July 2026: h(n) <= n^(1/2) exp(C sqrt(log n)) and (1+sqrt(8n-7))/2 <= h(n) (ProofCouncil, arXiv 2607.09474, Thm A.1). So the exponent is exactly 1/2; the CURRENT best upper bound is n^(1/2+o(1)), NOT n^(2/3), and O(sqrt n) is disproved. Best lower bound: sqrt(n) exp(c sqrt(log n / log log n)) (Sarfraz-Ahmed, Zenodo, 19 Oct 2026, unrefereed, Lean). True order is open.

| # | Our result | Class | Closest prior art |
|---|---|---|---|
| 1 | exponent 1/2; (3^q-2^q)m^q values on m^(2q-1) points; exp(4.1 sqrt log n) | N1 (rediscovery, minor variant) | PC26 Lemma A.6, Prop A.8, Thm A.1 (same separated suspension) |
| 2 | h(n) >= ceil(sqrt(2n-1)) | N1, and weaker | PC26 Prop A.4: h(n) >= (1+sqrt(8n-7))/2 (uses D-D <= |D|^2-|D|+1) |
| 3 | h_2(n) = Theta(n^(2/3)) | N1 | Freiman-Lev/GR99 (upper, planar lower credited to GR99 by SA26), SA26 Thm 1.2 (d=2) |
| 3b | h_d = Theta-order n^(e_d) recursion (our Result 5) | N1 (preprint-level) | SA26 Thm 1.2: identical recursion and table |
| 4 | h(n)=n for n<=6, h(7)=6, all dimensions | N2 candidate (not found) | none found in PC26, SA26; unverified vs HLP08/GR99 |
| 5 | zero-import Lean file | N2 in packaging only | PC26 and SA26 have mathlib-based Lean proofs |

**Construction validity:** no error found. Python rebuild of S_k gave exact sizes m^(2q-1) and |D_+| = 8,21,40,65 (q=2), 114, 877 (q=2,4 dims), all <= (3^q-2^q)m^q. Lean file compiles; `#print axioms` shows only propext/Classical.choice/Quot.sound. Z^q vs Z_{>=0}^q is immaterial (D_+ is translation invariant; our points are already >= 0).

**Beats or matches state of the art?** Matches, does not beat. Same exponent and same sqrt(n) exp(O(sqrt log n)) shape as PC26. Only technical differences: we use dimension 2^k (PC26 uses 3*2^s-1; ours is more dimension-efficient, e.g. 4/7 at d=4 vs d=5) and give an explicit constant 4.1. Not a new theorem.

**Novelty claims that survive:** only Result 6 (small n exact values, computer-assisted, all dimensions) and the Lean packaging. Do not claim items 1 to 3 as new.
