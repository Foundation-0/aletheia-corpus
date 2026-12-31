# Report: full-vector Glennie bounds and a reusable F₄ reduction on J₃(𝕆)

## Verdict
- **8/81 is the sharp global maximum of ‖G₈‖² on spin-1 triples**, with a direct proof and all equality cases. Whether the proof is new is not established.
- The 81 → 29 reduction is complete on every stratum. It solves G₈ and the Jordan associator. **It does not solve ‖G₉‖²**: it only shortens it.

## Theorems (G₈ in the scale ⟨G₈,C⟩ = 3Q₈; the doubled scale has 32/81)
| # | Statement | Tag |
|---|---|---|
| 1 | A diagonal, B normal, C arbitrary: ‖G₈‖² = 2Δ(a)²(stv)²e₂(M_C M_C*) | N2_provisional |
| 2 | sup‖G₈‖² = 8/81, by three sum-of-squares identities; it implies \|Q₈\| ≤ 4/27 | value N0, proof N2_provisional |
| 3 | Equality: exactly two F₄-orbits of spin-1 triples (Q₈ = ±4/27); a circle of orbits among traceless normalised triples | N2_provisional |
| 4 | All triples: ‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592, Q₈² ≤ (det Γ₃)³/23328, both sharp | N2_provisional |
| 5 | Positive critical values on the three spheres (squared norms 2): only 2/27 (not a local maximum) and 8/81. Without the norms, rank 2 gives (2/27)n_A³n_B³n_C², n_X = ½‖X₀‖² | N2_provisional |
| 6 | 81D → 29D reduction, onto on every stratum, no hidden extremisers. The last quotient (by SU(3), to Gram matrix and determinant) is bijective at every rank; the full parametrisation is injective on the open stratum and potentially redundant elsewhere. Redundancy is not forced there: simultaneously diagonal triples with simple ordered C (stabiliser dimension 28) have unique slice representatives, while triples with A = 0 can have several. For a repeated eigenvalue the stabiliser is decided by the two half-spin projections, not by the visible slots | N0 in substance, tables N1 |
| 7–9 | For nonzero invariants: collision multiplicity = lowest order along the 9-dimensional block, computed at c ≠ c₃ and continued to scalars; representation criterion; residual depends on frames only iff degree = 3m | N1 |
| 10 | Traceless A,B,C: each pairing of G₉ with a unital Jordan word of degree ≤ 2 is a scalar factor times Q₈. At squared norms 2 the sharp suprema are 8/9 for I, A², B² and 8/27 for C² | N1 |
| 11 | ‖[A,B,C]‖² ≤ ¼‖B₀‖²(‖A₀‖²‖C₀‖²−⟨A₀,C₀⟩²), so 2 on spin-1 triples. For normalised traceless triples equality is a circle of orbits with stabiliser Spin(7); the universal inequality has in addition the trivial cases and rescaled, sheared copies | inequality N1 (short consequence of Fox's sectional bound), equality cases N2_provisional |

## Controls (first-principles octonion matrices, separate from the main evaluator)
| Control | unnormalised | normalised |
|---|---|---|
| 1 | Q = −4, ‖G₈‖² = 72 | Q = −4/27, ‖G₈‖² = 8/81 |
| 2 | Q = 0, ‖G₈‖² = 40 | Q = 0, ‖G₈‖² = 5/729 |

## Complexity (exact monomial counts)
| Objective | raw, 81 variables | slice, 39 variables | reduced |
|---|---|---|---|
| ‖G₈‖², standard gauge | ≥ 1 696 176 | 1 696 176 | 34 830 |
| ‖G₈‖², differentiated argument transverse | same function | 2 736 | 171, or one product |
| ‖G₉‖² | ≥ 1 681 008 | 1 681 008 | 34 482 in all three gauges |
| 16‖[A,B,C]‖² | 902 064 | 463 | 243 |

The raw counts for G₈ and G₉ are only bounded, not computed.

## Obstructions and negative results
- **Repeated eigenvalues:** ‖G₈‖² can reach its global maximum where C has eigenvalues proportional to 1,1,−2 and Q₈ = 0.
- **Spin-1 spectra are not enough:** tr(A∘B∘C) has a spin-1 supremum in [9/8, 2/√3), but the value 2/√3 for general spectra.
- **G₉:** no product with one factor per argument in the three gauges considered; the sign of its third term breaks SL₃-invariance; G₉ ≠ 0 at *some* zeros of Q₈. Common zeros exist, for example all simultaneously diagonal triples.
- **Spin-1 values and divisibility:** with r = n−3m, spin-1 labels determine the objective on the traceless plane for r ≤ 2. For r ≥ 3, homogeneity and divisibility alone leave exactly r−2 parameters for an arbitrary binary residual. For restrictions of invariants at a specified pair (A,B) and frame, max(0, r−2) is only an upper bound: disc(C)+Q₈·det(C₀) has n = 6, m = 1, r = 3, but at A = B = 0 the kernel for invariants is 0.
- **Associator:** the maximisers sit on the most degenerate relevant stratum, det M_B never occurs, and the useful variables are eigenvalues outside the 29 coordinates.

## Open
- The spin-1 supremum of tr(A∘B∘C); 9/8 is conjectured from a numerical search only.
- sup‖G₉‖² for general traceless C. The spin-1 value v ≈ 0.69336 is quoted from the earlier study, not reproved.
- Critical points of ‖G₈‖² restricted to spin-1 triples.

## Deviations from the brief
- **Missing sources:** the scalar G₈ manuscript and its verifier were not staged; the issue text and the two G₉ studies were present under other names. No study file outside `sources/` was opened. The scalar bound was therefore proved from scratch, and the code comparison with that verifier **was not done**; a separate matrix evaluator replaces it.
- **Amendment:** the rescaled Banach argument was checked and agrees (36M² = 8/81). The new proof does not depend on it.
- `sympy` was not installed; everything uses the standard library.

## Verification
| Item | Result |
|---|---|
| `verify_f4_glennie_reduction.py` | 83 of 83 checks, 2682 items |
| `mutate_f4_glennie_reduction.py` | 162 of 162 killed, 0 survived, 0 misattributed, 0 killed only by an unexpected exception; attribution is local to the group; every check has a mutant |
| `run_r4.py` | 3 modes, identical output, empty stderr; source gate passed; wrong command lines (also `--jobs ²`) exit with 2 and without a traceback |

The program certifies identities, ranks and counts. The connecting arguments are written proofs. The literature was checked only in part: D. J. F. Fox, *Sectional nonassociativity of metrized algebras* (arXiv:2211.01073v3, Theorem 6.3, equation (6.11), p. 18) already contains the sharp bound behind the operator-commutator corollary. All N2 tags are provisional.

## Digests
This report contains no digests. `SHA256SUMS.txt` lists the SHA-256 digests of the six files, including this one; `R4_RECEIPT.json` lists those of the manuscript and the three programs. Both are written by `run_r4.py --write`, and `run_r4.py` rejects a report or manuscript with an embedded digest.
