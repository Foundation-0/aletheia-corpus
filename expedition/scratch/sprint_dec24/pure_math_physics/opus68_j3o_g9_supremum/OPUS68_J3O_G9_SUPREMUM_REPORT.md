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
| 3 | Maximisers are critical in all directions, including the non-spin direction N = diag(1,−2,1); Hessian inertia (+,−,0): (0,23,52) on all three spheres, (0,22,28) with C fixed; strict local maximum modulo F₄ also for general C | N1_provisional |
| 4 | All traceless normalised triples: ‖G₉‖² ≤ 3v ≈ 2.0801 (not sharp) | N1_provisional |

## Normalisation audit
- G₉ = H₉(x,y,z) − H₉(y,x,z), H₉ = {U_x z, U_{y,x}U_z y²} − U_xU_zU_{x,y}U_y z, with {x,y} = xy+yx and U_{x,z}y = xyz+zyx. In the free associative ring H₉ = xzxxzyyzy + yzyyzxxzx, with coefficients 1.
- The earlier evaluator `G9x128` is exactly 128·G₉. **v is in the textbook normalisation; conversion factor 1.**
- G₈ scale: **`G8x64` = 64·G₈ = 128·∇_C Q₈** in the trace metric. The factor is 64 relative to the identity G₈ built from H₈ = {U_xU_y z, z, {x,y}} − U_xU_yU_z{x,y}, and 128 relative to the gradient of Q₈. The reason is {A,B} = 2A∘B, which doubles both terms, so G₈ = 2∇_C Q₈ and ⟨G₈,C⟩ = 6Q₈. The two factors describe different reference quantities and do not conflict.

## Evidence scope
- *Tests on samples:* `G9x128` and `G8x64` agree with the separate evaluator on **four** seeded integer triples with nonzero values. Separately, the evaluator gives G₈ = G₉ = 0 on one quaternionic triple; that test compares no implementations.
- *Polynomial proofs:* the cyclic identity G₉ = A∘G₈(B,C,A) + B∘G₈(C,A,B) − C∘G₈(A,B,C) and the trace pairings are verified in 37 variables on a slice that meets every F₄-orbit (group R). The sampled version in group N is only a test.

## Proof architecture
1. F₄ and SL₂(ℝ) invariance in (A,B) reduce a triple to four vectors in ℂ⁴ and a scalar y; all 27 components of G₉ are given in closed form.
2. Zero diagonals: ‖G₉‖² ≤ E, and E ≤ v·w³ follows from monotonicity in three variables, symmetrisation, and a square certificate over ℚ(√2329) for one quartic.
3. Nonzero diagonals: the cross terms are absorbed by the determinant deficit 18y²enΔ, split 3/10 + 2/5 + 3/10. This leaves one-variable bounds and one two-variable polynomial inequality with an exact Bernstein certificate.
4. General C: G₉ at diag(c) is a combination of its values at three spin-1 elements; an exact dual certificate gives 3v.
Degenerate cases (dependent slots, rank drop, zero determinants) follow by continuity from the dense generic set, without division there.
5. Equality: the boundary y = √det S₂ = 0 is excluded in the original coordinates (E = O(y²)). For y > 0 the full SL₂ gauge comes first, and equality shows that it was orthogonal; only then is Spin(8) used alone.
6. Hessian: criticality is proved first. The derivative along N is given in closed form for arbitrary orthogonal columns and vanishes for lengths (s,m,m,s) at every angle. Then the orbit's tangent space lies in the kernel, and 23 (or 22) negative directions complete the inertia. Point error (< 2⁻¹³⁰) and final rounding (≤ 23·2⁻¹²⁰) are bounded separately against the shift 2⁻²⁰.

## Structure
- ‖G₉‖² depends on (A,B) only through A∧B when C is spin-1. G₈ and G₉ vanish on quaternionic triples; G₉ vanishes if the four-vector matrix has rank ≤ 2.
- For spin-1 C, diag G₉ = Q₈·(1,4,1), so the diagonal vanishes exactly on {Q₈ = 0}. ‖G₈‖² and ‖G₉‖² have different maximisers.
- The 23 (or 22) nonzero Hessian eigenvalues are listed as roots of polynomials of degree ≤ 3 over ℚ(√2329). They were **identified from 150-digit values, not proved**; only the inertia is proved.

## Verification
| Item | Result |
|---|---|
| `verify_j3o_g9_supremum.py` | 84 of 84 checks passed (2875 items), exact arithmetic only |
| `mutate_j3o_g9_supremum.py` | 107 of 107 mutants killed (exit code 1, empty stderr, no exception, assigned check fails first), 0 survivors, 0 misattributed; 11 baselines and 5 command-line cases also pass |
| `run_r4.py` | `-I -B`, `-I -O -B`, `-I -B -W error`: exit 0, empty stderr, byte-identical output |
| Lint | 0 asserts, 0 float or complex literals, 0 true divisions in all three programs |
| Oracle | separate octonion table, product formula and evaluator; agrees with the main evaluator |

## Limits
- The connecting arguments are written proofs, not formalised in a proof assistant. They had one independent audit; the repairs made after it have not been re-audited.
- Novelty tags are provisional; no literature search was made (work was offline).

## SHA-256
| File | SHA-256 |
|---|---|
| `MANUSCRIPT.md` | `cba3643d5c26f5c78c15a1741d6199edfb2b4d8d25cab7b03afe1b31db0e19fe` |
| `verify_j3o_g9_supremum.py` | `de83132d10f7d2a3823c9efd4a9620e52ba6b2e46ba9d43666805b8bac96f131` |
| `mutate_j3o_g9_supremum.py` | `98cf27394572175193a25e6af4d8b2c7eaf313e02ac5025e0b460d21cca5480c` |
| `run_r4.py` | `25769f7abf1d0a293a649e9a043f332a42aca4393435cdad2f7f57aad03ee1e0` |
| `R4_RECEIPT.json` | `87fe382f7c09a508c4ddaf1b524f5cae0f92e41da602ad947bde69f05615ccbf` |

This file and `SHA256SUMS.txt` are not listed in the table; the hash of this file is in `SHA256SUMS.txt`.
