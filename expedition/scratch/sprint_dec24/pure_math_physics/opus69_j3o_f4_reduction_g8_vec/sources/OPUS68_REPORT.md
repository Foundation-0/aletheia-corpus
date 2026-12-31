# Report: the supremum of ‖G₉‖² on spin-1 triples of J₃(𝕆)

## Verdict
**The conjecture sup‖G₉‖² = v on spin-1 triples is proved**, with v = (50053 + 95489√2329)/6718464 ≈ 0.6933616.
The proof needs only C to be spin-1; A and B may be arbitrary traceless elements of squared norm 2.

**Not proved:** sup = v when C is an *arbitrary* traceless element with tr C² = 2. There the certified result is v ≤ sup ≤ 3v.

## Theorems
| # | Statement | Tag |
|---|---|---|
| 1 | C spin-1, A, B traceless: ‖G₉‖² ≤ v·w³, w = ¼(‖A‖²‖B‖²−⟨A,B⟩²); so sup = v, attained | N2_provisional |
| 2 | Maximisers with C spin-1 form exactly two F₄-orbits (sign of Q₈, exchanged by A↔B); trivial stabiliser, dimension 52 | N2_provisional |
| 3 | Hessian inertia (+,−,0): (0,23,52) on all three spheres, (0,22,28) with C fixed; strict local maximum modulo F₄ also for general C | N1_provisional |
| 4 | All traceless normalised triples: ‖G₉‖² ≤ 3v ≈ 2.0801 (not sharp) | N1_provisional |

## Normalisation audit
- G₉ = H₉(x,y,z) − H₉(y,x,z), H₉ = {U_x z, U_{y,x}U_z y²} − U_xU_zU_{x,y}U_y z, with {x,y} = xy+yx and U_{x,z}y = xyz+zyx. In the free associative ring H₉ = xzxxzyyzy + yzyyzxxzx, with coefficients 1.
- The earlier evaluator `G9x128` is exactly 128·G₉. **v is in the textbook normalisation; conversion factor 1.**
- The reported factor-2 problem for G₈ was **not reproduced**: `G8x64` is exactly 64·G₈ for H₈ = {U_xU_y z, z, {x,y}} − U_xU_yU_z{x,y} (free-ring coefficients 64), and it agrees with a separate evaluation on five integer triples. A factor 128 would need a different definition of G₈.

## Proof architecture
1. F₄ and SL₂(ℝ) invariance in (A,B) reduce a triple to four vectors in ℂ⁴ and a scalar y; all 27 components of G₉ are given in closed form.
2. Zero diagonals: ‖G₉‖² ≤ E, and E ≤ v·w³ follows from monotonicity in three variables, symmetrisation, and a square certificate over ℚ(√2329) for one quartic.
3. Nonzero diagonals: the cross terms are absorbed by the determinant deficit 18y²enΔ, split 3/10 + 2/5 + 3/10. This leaves one-variable bounds and one two-variable polynomial inequality with an exact Bernstein certificate.
4. General C: G₉ at diag(c) is a combination of its values at three spin-1 elements; an exact dual certificate gives 3v.
Degenerate cases (dependent slots, rank drop, zero determinants) follow by continuity from the dense generic set. Equality is treated separately.

## Structure
- ‖G₉‖² depends on (A,B) only through A∧B when C is spin-1. G₈ and G₉ vanish on quaternionic triples; G₉ vanishes if the four-vector matrix has rank ≤ 2.
- For spin-1 C, diag G₉ = Q₈·(1,4,1), so the diagonal vanishes exactly on {Q₈ = 0}. ‖G₈‖² and ‖G₉‖² have different maximisers.
- The 23 (or 22) nonzero Hessian eigenvalues are listed as roots of polynomials of degree ≤ 3 over ℚ(√2329). They were **identified from 150-digit values, not proved**; only the inertia is proved.

## Verification
| Item | Result |
|---|---|
| `verify_j3o_g9_supremum.py` | 72 of 72 checks passed (2623 items), exact arithmetic only |
| `mutate_j3o_g9_supremum.py` | 86 of 86 mutants killed, 0 survivors, 0 misattributed; 9 baselines and 5 command-line cases also pass |
| `run_r4.py` | `-I -B`, `-I -O -B`, `-I -B -W error`: exit 0, empty stderr, byte-identical output |
| Lint | 0 asserts, 0 float or complex literals, 0 true divisions in all three programs |
| Oracle | separate octonion table, product formula and evaluator; agrees with the main evaluator |

## Limits
- The connecting arguments are written proofs, not formalised in a proof assistant, and have had no outside review.
- Novelty tags are provisional; no literature search was made (work was offline).

## SHA-256
| File | SHA-256 |
|---|---|
| `MANUSCRIPT.md` | `2a222a7da97c344733b84d1829594d8c410c563d80b8a0a49c28d31af5ab8b0d` |
| `verify_j3o_g9_supremum.py` | `c256bf6ee0010248706837add6f318e2fb9d9a194015fd22c859a6affb7d0381` |
| `mutate_j3o_g9_supremum.py` | `6a3abf91e3a2df2647266157db179522167a12dbce8f57a21b14924c8cf90860` |
| `run_r4.py` | `25769f7abf1d0a293a649e9a043f332a42aca4393435cdad2f7f57aad03ee1e0` |
| `R4_RECEIPT.json` | `27417a7382b8936380f57983f36f5f1875cb4672fec9e9e01dde8e44856cec4b` |

This file and `SHA256SUMS.txt` are not listed in the table; the hash of this file is in `SHA256SUMS.txt`.
