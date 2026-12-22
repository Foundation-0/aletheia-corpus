# LPI274A: Brouwer's conjecture S_k(G) <= m + k(k+1)/2

**Verdict: no counterexample, and Brouwer's conjecture is NOT resolved. Grade N1: new-looking conditional theorems, novelty unchecked (no literature access in this run).**

## 1. Search (probe_brouwer_open.py, exact; search_helper.c, floating point annealing)
- numpy was unavailable, so annealing is in C: 107 million proposed moves (non-split runs skip some), n in {10,11,12,13,14,16,18,20}, k = 3..6. No violation.
- The probe certifies 1636 (graph,k) pairs exactly, n = 10..24, k = 3..8 (integer characteristic polynomial, exact Descartes root counts). 0 violations. Same output in all 3 modes. This is sampling, not exhaustion.
- Annealing itself is floating point only; just the 64 minimisers were re-certified.

| k | min gap, all | min gap, non-split graphs | non-split minimiser |
|---|---|---|---|
| 3 | 0 (threshold) | 0.6270912 | K_1 join (C4 + 15 pendants at one vertex), n = 20 |
| 4 | 0 (threshold) | 0.6296613 | K_2 join (C4 + 14 pendants), n = 20 |
| 5 | 0 (threshold) | 0.6325737 | K_3 join (C4 + 13 pendants), n = 20 |
| 6 | 0 (threshold) | 0.6359017 | K_4 join (C4 + 12 pendants), n = 20 |

- Minimisers are identified by matching exact gap enclosures (and inspecting some adjacency matrices), not by an isomorphism test.
- All 77 cases with gap < 0.05 are split graphs; the 70 exact zeros are the threshold ones.
- Conjecture from this data (unproved): every non-split graph has gap_k > 2 - sqrt(2) = 0.58579. The C4 family approaches it (certified above it for p = 1..20; limit derived by hand).

## 2. Lean (BrouwerSpectralBounds.lean): RC 0, zero imports, 0 sorry, 0 axiom declarations, 47 theorems, 20 guards
19 guards read [propext, Classical.choice, Quot.sound] (from `grind`), so the `[]` target was missed; only the K_3 join 3K_1 equality certificate is `[]`.
Results are about energy = sum over edges |X_u - X_v|^2 for every orthonormal k-frame X over an ordered ring/field. Over the reals this is S_k by Ky Fan's principle, which is cited, NOT formalized.
- `hub_peeling` (any G, k, hub set A, |A| = h, B = V - A): if G[B] has certificate (Lam, R0) and each hub has d_a neighbours in B with h+Lam < d_a and h+Lam <= (d_a-h-Lam) eps, then S_k <= m + e(A) - e(B) + (h+Lam)(k-h) + R0 + h(1+eps).
- `hub_recursion`: Brouwer at k for G follows from slack in the level k-h bound for G[B]. `brouwer_three_one_hub` is k = 3, h = 1.
- `brouwer_k_hubs` (all n, all k >= 1): if k vertices A each have >= (k+1)(k+2D) neighbours outside A, where D bounds the degrees in G - A, then Brouwer holds at k, unless A is a clique and G - A is edgeless.
- `brouwer_high_degree_cover` (all n, k): if a vertex cover A of size h has every vertex with >= h^2+h neighbours outside A, Brouwer holds at k whenever (k-h)(k-h+1)/2 + nonedges(A) >= 1.
- The excluded cases above are split graphs, where Brouwer is already known.
- Also: m <= k(k+1)/2 case; Zagreb inequality r S_k^2 + k(2m-S_k)^2 <= k r (M_1+2m), r = n-1-k, and its criterion (for abstract sequences); complement identity energy(G) + energy(G^c) = nk - |sum X_v|^2; matchings with >= 2k edges are removable.

## 3. Novelty, bluntly
- **N0**: Zagreb/Cauchy bound, complement duality, few-edges case, matching removal, threshold equality.
- **N1**: hub peeling and its corollaries, and their formalization. The hypotheses need large hub degrees; they do not cover general graphs at k = 3. I do not know of these statements in print, but could not check.
- **N2**: none. General k >= 3 is untouched by this work.
