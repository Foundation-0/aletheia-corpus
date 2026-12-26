# Claims (and their status)

| # | Claim | Status |
|---|-------|--------|
| C1 | 2D base `B2 = X4 x (1/6,1/2)` with `F2` satisfies `IsLatticeBlock4 2` (universal over scale `s>0`, Int arithmetic) | Lean-verified (6 kernels) |
| C2 | Property D2 at `(0,1/2)`: no triple in `B2` sums to `(0,1/2)` mod 1 | Lean-verified |
| C3 | Exact 3-AP `(1/9,2/9),(2/3,1/3),(2/9,4/9)` in `B2`, all with `F2 = 89/320` | Lean-verified + Python exact |
| C4 | All five negative wrap pairs excluded (algebraic core, Lemma 2); positive-wrap gaps > 1/2, 1/2, 3/2 on `w > -1/8` | Lean-verified |
| C5 | Shifted-domain bound `w > g*T - kappa/2 > -1/100` for the n=49152 tower parameters | Lean-verified (exact Q) |
| C6 | `C_4 < 2.505332346` and `C_{4,nat} < 2.085825997` follow from `lambda = 145129603/250000000` | Lean-verified (atanh chain) + Python |
| C7 | Lexicographic-compactness lift of the above to a `IsLatticeBlock4 2^(d+1)` tower of volume `(5/9) * vol_k3` | **Paper proof only** |
| C8 | `r_4(N) >= N 2^(-2.505332346 sqrt(log2 N))` and odd-modulus `(0.580518412 m)^(n-o(n))` for this *direct* construction | Conditional on C7 and the standard Behrend bridge |
| C9 | Improvement over Strijker's direct k=4 construction by 0.001918 | True as a comparison of direct constructions |

**Not claimed:** any improvement of the best known `C_4` (already implied by `C_4 <= C_3`), any resolution of Erdős #142, peer review.
