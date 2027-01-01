# Portal A — Arnold & Vassiliev, bare operators (LPI-495)

Phase-1 only. No Lean packaging. Grades below are from exact Python checks in `probes/` plus direct reads of the live operators, not from shared vocabulary.

Corpus touchpoints, read this session:

- `cartography/epistemic_rag.sqlite` (2052 nodes, 30208 edges, built `2027-01-01T12:00:23Z`). `portal_ingest_interpose.py` on the stripped operator text returned **3/7** pillars (`pure_math_formal`, `architecture_silicon`, `bio_connectome`). The connectome hit is a lexical smuggle. The only neighboring live node among the eight RAG hits that matches an operator in this note is `lpi:LPI-492`.
- `verification/AUDIT_LOG.md` tail (`2027-01-01T11:50Z`): `math0#643` signed-tree Schur inertia, `math0#648` `DssGlideTransfer.lean` (193 theorems; the float MHD eigensolver was excluded), `kernels#127` Zorn mod 256, and the Stage-1B split that quadratic metallic clocks are **N0** while `γ_3 < 26/27` is the cubic survivor.
- `cartography/crystals/coordinator_crystal.md` Q1–Q2 (there is no `cartography/CRYSTAL.md`).
- `cartography/PI_IDEAS_LEDGER.md` tail through `LPI-501`.
- Source of the operators, not summaries: `grok_u3_dss_glide_transfer/lean_dss/DssGlideTransfer.lean`, `grok_buckmaster_lean_foundations/signed_tree_index/SignedTreeInertia.lean`, `grok_e8_octonion_zorn_silicon/lean_zorn/ZornOctonionSilicon.lean`, `retro_eim1/clock.part.md`.

Probes (all `python3 -I -B` and `python3 -I -O -B`, exit 0):

- `probes/arnold_casimir_vs_dss.py`
- `probes/cartan_zorn_f2.py`
- `probes/sail_discriminant_monodromy.py`

Neon’s K1-as-N2, K5-as-weft, and “ADE trinity” lines are not accepted as stated. What survives is narrower and is stated as a typed map or a typed obstruction.

---

## 1. Arnold, `SDiff`, energy–Casimir — not `DssGlideTransfer`

**Arnold’s operator (1966), finite-dimensional shadow he used first.** On the rigid body, the Euler equation is the geodesic equation for a left-invariant metric on `SO(3)`. Energy and the squared-momentum Casimir are

`E = Σ m_i² / (2 I_i)`, `C = |m|² / 2`.

At a principal rotation `m = (1,0,0)` the combination `H = E + λ C` has a critical point exactly at `λ = -1/I_1`. The Hessian is diagonal,

`h_i = 1/I_i - 1/I_1 = (I_1 - I_i)/(I_1 I_i)`,

and `dC` kills the first axis, so the Casimir fiber is the `(m_2, m_3)` plane. Exact inertia:

| axes | fiber Hessian | fiber inertia | full inertia |
|---|---|---|---|
| `I = (3,2,1)` max | `(1/6, 2/3)` | `(2,0,0)` | `(2,1,0)` |
| `I = (1,2,3)` min | negative | `(0,0,2)` | `(0,1,2)` |
| `I = (2,3,1)` intermediate | `(-1/6, 1/2)` | `(1,0,1)` | `(1,1,1)` |

The intermediate axis is the tennis-racket theorem: the fiber form is indefinite. The max and min axes are definite. That definiteness is Arnold’s stability test.

**The Schur step we already have.** `SignedTreeInertia.complete_square` / `bin_split_pivot` is Haynsworth’s inertia additivity over `Rat`:

`a x² + 2 b x y + c y² = a (x + (b/a) y)² + ((a c - b²)/a) y²`.

Checked at `(a,b,c) = (2, 1, -3)`: Schur complement `-7/2`, inertia `(1,0,1)`, and the two sides agree at `(x,y) = (3/2, -2)` (both `-27/2`). Restricting Arnold’s Hessian to `ker dC` is this same elimination. The typed map is

`In(D²(E+λC) |_{ker dC}) = In(Schur of the Casimir block)`,

implemented by the signed-tree Schur step. It does not mention Navier–Stokes.

**What `DssGlideTransfer.lean` actually proves.** Reading the statements, not the title: `visc_adv_classification` forces the NS pair `(a,b) = (1/2, 1/2)`; `mhd_classification` forces `c = 1/2`; `hall_four_term_obstruction` says viscosity, advection, Lorentz, and Hall have no common degree at fixed ion inertial length; `buoyancy_forces_three_halves` forces Boussinesq `p = 3/2`. Those are identities among rational scaling degrees. They are not a Hessian on a coadjoint orbit, and they do not compute Sylvester inertia.

**Obstruction, not a transfer.** Gyroscopic witness, exact, not floating:

`q̈ + g J q̇ + d q̇ - q = 0`, `g = 3`.

At `d = 0` the characteristic polynomial is `λ⁴ + 7 λ² + 1`. Both roots `ζ = λ²` of `ζ² + 7 ζ + 1` are negative because their sum is `-7`, their product is `1`, and the discriminant `45 < 49`, so `√45 < 7`. The eigenvalues are pure imaginary: marginal linear stability. For every `d > 0` the coefficient of `λ` is `-2 d < 0`, so the polynomial is not Hurwitz.

The potential in that example is negative definite. Stability at `d = 0` is gyroscopic. Arnold’s hypothesis is the opposite: a definite second variation. Small Rayleigh damping does not overturn a definite fiber (the max-axis fiber `(1/6, 2/3)` stays positive). Damping does overturn gyroscopic marginal stability. Viscous DSS sits on the damped side of this dichotomy. Exporting an ideal energy–Casimir sign to `DssGlideTransfer` or to the 40-step float monodromy is a change of operator.

The audit already records two spectral radii for `mhd_dss_monodromy_engine.py`, `1.16157731` and `0.943398113`, which disagree about `ρ ≷ 1`. Until that monodromy matrix is an exact rational object, no Casimir inertia can be compared with it.

**Verdict.** `HOLD_NO_PR` on “Arnold Casimir ⇒ MHD/DSS stability”. Keep the rigid-body fiber inertia and the Haynsworth identification with `math0#643` as **N1**. Do not mark it N2.

---

## 2. Cartan discriminant mod 2, and the Zorn multiplication we actually have

Poetic trinities (`R, C, H, O` as a slogan, icosahedron / octahedron / tetrahedron) are refused. The operator that is real is the Gram matrix of the simple roots, reduced mod 2.

Bareiss determinants and `F_2`-coranks, computed:

| diagram | `det C` | radical dim of `C mod 2` |
|---|---|---|
| `A_n` | `n+1` (checked `n = 1,2,7`) | |
| `D_4`, `D_5` | `4` | `D_4`: **2** |
| `E_6` | `3` | **0** |
| `E_7` | `2` | **1** |
| `E_8` | `1` | **0** |
| `G_2` | `1` | **0** |
| `F_4` | `1` | |

For a simply-laced root lattice, `q(α_i) = 1` and the polar form is `1` exactly on Dynkin edges, because `C_ii = 2 ≡ 0` and `C_ij = -1 ≡ 1`. So on `F_2^n`

`q(n) = Σ n_i + Σ_{edges ij} n_i n_j`.

The `E_8` form has **136** zeros. Nondegenerate quadratic forms on `F_2^8` have either `2^7 + 2^3 = 136` or `2^7 - 2^3 = 120` zeros, and that count is the Arf invariant. `D_4` has **4** zeros and radical dimension 2, so it is not in the nondegenerate class.

**Zorn, from the Lean multiplication, not from a nickname.** `ZornOctonionSilicon.mul` is

`(a,b,u,v) * (c,d,p,q) = (a c + u·q, b d + v·p, a p + d u - v×q, c v + b q + u×p)`,

`N = a b - u·v`.

Reduced mod 2 (the integral minus becomes plus), on all `256 × 256` products:

- `N(xy) = N(x) N(y)` for every pair (`0` failures). The integral identity survives.
- **136** elements of norm 0. Same count as `E_8`.
- Polar radical has size 1, so dimension **0**.
- **2025** ordered pairs of nonzero zero-divisors.
- The two-sided ideal generated by every one of the 255 nonzero elements is the whole 8-dimensional algebra. The `F_2`-algebra is simple.

Classification: two nondegenerate quadratic forms over `F_2` of dimension 8 with the same number of zeros are isomorphic. Therefore

`q_{E_8} ≅ N_{Zorn(F_2)}`

as quadratic forms, and `q_{D_4}` is not isomorphic to either, because its radical has dimension 2.

This is not an exhibited algebra isomorphism `O_{E_8}/2 ≅ Zorn(F_2)`, and it is not a construction of a nilpotent ideal inside a separate algebra called `O_{D_4}/(2)`. `kernels#127` multiplies the integral Zorn algebra mod 256. Mod 2 is the associated radical picture of that same multiplication table: split (zero divisors) and simple, with the `E_8` norm class. `D_4` cannot supply that norm class.

**Verdict.** **N1**, escalate only the quadratic-form statement. Refuse the trinity prose and refuse any claim that a chord diagram produced this isomorphism.

---

## 3. Sails and the metallic clock — quadratic is N0, cubic discrepancy is exact

**k = 2.** Consecutive Fibonacci vertices `(F_{n+1}, F_n)` of the golden sail have edge determinants `+1, -1, +1, …` through 12 vertices. The absolute values are the partial quotients of `φ = [1;1,1,…]`. Stage 1B Q2 and the audit already mark this quadratic norm-`-1` clock as **N0** (Schmidt 1980). Reproduced, not reopened.

**k = 3.** The companion of `X³ - X² - X - 1` in `GL(3, Z/qZ)` has orders

| q | order |
|---|---|
| 26 | 168 |
| 27 | **117** |
| 28 | **48** |

Forward orbit of `p/q` under multiplication by `β`, digit `0` or `1` according to the sign of `a + b β + c β² - q`, with the basis independence shortcut that the form is an integer iff the `β` and `β²` coefficients vanish:

- `25/26` returns to `(25,0,0)` at step 168, last digit 0.
- `26/27` at step 117 ends at a coefficient gap `(-54, -27, 27) = 27 (-2, -1, 1)`, i.e. the state has moved by `β² - β - 2`.
- `27/28` at step 48 ends at `28 (-2, -1, 1)`.

Those orders and that discrepancy are the ones in `clock.part.md` (`N = 117` and `N = 48`, `T^N x - x = β² - β - 2`). The ordinary continued fraction of the same real `β`, computed from a dyadic enclosure of width `2^{-200}`, begins

`[1; 1, 5, 4, 2, 305, 1, 8]`.

Each partial quotient was constant on the whole enclosure, so it is exact. It is not a `{0,1}` greedy itinerary. The 1-dimensional sail (ordinary continued fraction) and the clock are different maps as soon as a partial quotient is `≥ 2`, which happens at the third place (`5`).

The clock’s return predicate is boundedness of the conjugate history (`x ∈ ∩ C_n` in `clock.part.md`). That is the contracting projection of the lattice set whose convex hull is Arnold’s higher-dimensional sail. For `k = 2` the sail is a path and the two descriptions coincide (N0). For `k = 3` the ordinary CF throws away the conjugate bound that creates the gap below `26/27`.

**Verdict.** Do not reopen quadratic clocks. The cubic witness `26/27`, `27/28` is an exact recomputation of an audited **N1** fact. No new unlock beyond `LPI-454` H2.

---

## 4. Discriminant complement, A1 / A2, and what is not a weight system

### Lee–Yang A1, two spins

Clear the fugacity factor. With `t = e^{-2K} > 0` the two-spin polynomial is

`μ² + 2 t μ + 1`, discriminant `4(t² - 1)`.

- Ferro, `t = 1/2`: discriminant `-3 < 0`. Complex conjugate roots, product 1, on the unit circle.
- `t = 1`: discriminant `0`, double root `μ = -1`. This is an **A1** point (two roots have collided).
- Antiferro, `t = 2`: discriminant positive, sum `-4`, product `1`. Because `√3 > 1`, one root is `< -1` and the reciprocal root is in `(-1, 0)`. They have left the circle.

So the sign of this discriminant is the Lee–Yang chamber wall. It is the same A1 stratum Vassiliev denotes by `Σ` in a 1-parameter family, and the same fold Arnold denotes by `A_1`. It does **not** prove `[x^k] Pal_n^G(x) ≥ 0`. Coefficient positivity of `Pal_n^G` remains the `LPI-493` U-1 conjecture (proved there only for `n = 1, 2`). A discriminant sign and a coefficient sign are different functionals on different polynomials.

### A2 germ of the odd quintic, separate from any float schedule

`f(σ) = (15/8) σ - (10/8) σ³ + (3/8) σ⁵`.

Exact values at `σ = 1`: `f = 1`, `f' = 0`, `f'' = 0`, `f''' = 15`. Thus `g = f - 1` has a zero of order exactly 3, which is Arnold’s **A2** germ (right-equivalent to `x³`), not an A1 fold and not a regular fixed point. A floating schedule that only reaches `f'(1) ~ 10^{-8}` is an approximation of this germ. The germ itself is the rational map above.

### Branchless arithmetic cannot select a root

The involution `√Δ ↦ -√Δ` fixes `Q(s, p)` and swaps the two roots of `z² - s z + p`. At `(s, p, Δ) = (0, -1, 2)` the roots are `+1` and `-1`. No element of the coefficient field implements that swap.

Finite check: the six monomials of total degree `≤ 2` in `(s, p)`, evaluated on the split quadratics with larger roots

`(s,p,r) = (3,2,2), (5,6,3), (5,4,4), (6,5,5), (7,10,5), (0,-1,1)`,

give an inconsistent exact linear system (rank 5, nonzero residual row). So no polynomial selector of degree `≤ 2` exists even before the Galois argument.

`kernels#128`, as recorded in the audit, is a straight-line algebraic multiplier (Howell–Lafon / `M_8` baselines): a polynomial map, trivial monodromy, topological complexity 0 for “evaluate the product”. Root selection is a nontrivial local system on the complement of the discriminant. The obstruction is: that multiplier cannot be a root-finder. The formula `TC_alg(d) ≥ d - min_p D_p(d)` was **not** re-derived here and is not adopted.

`weft-loom#104` is residual access (invariant-only / output-only streams). It is not the branched cover `{(p, z) : p(z) = 0} → P_d \ Σ`. Refused.

### Chord diagrams, `G_2`, `S^7/G_2`

A Vassiliev weight system of finite type is a scalar on chord diagrams modulo the 4T (or STU) relations, built by contracting an invariant tensor of a Lie algebra. For `G_2` that Lie algebra is 14-dimensional (`Der` of the octonions). The Zorn carrier in our code is 8-dimensional. The norm form isomorphism of §2 does not produce a 4T-invariant. Refused.

Separately, `G_2` fixes `1` and acts transitively on imaginary units of a fixed length, so the orbit space of the unit octonions is the real part: `S^7 / G_2 ≅ [-1, 1]`. That quotient map is not a weight system either. `Spin(6)` on a 4-dimensional router is a third, again different, map. No identification.

### Kolmogorov–Arnold superposition, `J±`, `St`, Sturm–Hurwitz

Refused. The superposition theorem writes a continuous function of many variables as sums of continuous functions of one variable. It does not produce a finite-bit residual architecture. `J+`, `J-`, and strangeness are integers on immersed plane curves. Sturm–Hurwitz bounds the number of zeros of a high-pass trigonometric polynomial. None of these is the Schur inertia of a signed tree, and none was given a commuting diagram with `weft#104` or `beating-neural-nets`.

### Picard–Lefschetz versus `C69`

`C69` in `2612.31314v1`, as audited under `LPI-493`, is an isoperimetric coefficient obstruction: cubes minimize boundary, a high-T coefficient stays positive, and the free energy in the magnetic field satisfies no algebraic differential equation over `C(t)`. Picard–Lefschetz is a reflection on the vanishing homology of a fiber, around a discriminant. Both can obstruct algebraicity. They are not the same operator, and this session did not compute a vanishing cycle whose reflection equals the `C69` coefficient. Refused as an identification. The A1 monodromy that *was* computed is the quadratic Galois swap in §4, which is Picard–Lefschetz for the `A_1` fiber, and it lands on the root-selector obstruction above, not on `C69`.

---

## 5. Verdicts to hand the skeptic

| id | statement | grade | handoff |
|---|---|---|---|
| A1 | Arnold fiber inertia `=` Haynsworth / `math0#643` Schur, on the rigid body | N1 | keep as a lemma; not a DSS theorem |
| A2 | Definite Casimir vs gyroscopic damping (`g=3`, `k=-1`, `λ`-coefficient `-2d`) | N1 obstruction | `HOLD_NO_PR` on U-3 until the monodromy matrix is rational. The two published radii already disagree about `ρ ≷ 1` |
| A3 | `q_{E_8} ≅ N_{Zorn(F_2)}` (dim 8, radical 0, 136 zeros); `D_4` radical dim 2; Zorn(`F_2`) simple with 2025 zero-divisor pairs | N1 | quadratic-form statement only |
| A4 | Golden sail determinants `±1` | N0 | do not reopen |
| A5 | `26/27` gap `27(-2,-1,1)` at order 117; `27/28` at order 48; CF `[1;1,5,4,2,305,…]` ≠ `{0,1}` clock | N1 recomputation | already `LPI-454`; no new prover target |
| A6 | Two-spin Lee–Yang discriminant `4(t²-1)` is the A1 wall | N1 | does not prove `Pal_n^G` positivity |
| A7 | Odd quintic `(15/8,-10/8,3/8)` is an A2 germ (`f'''(1)=15`) | N1 | exact map, independent of any float schedule |
| A8 | Galois swap blocks every rational root selector; degree `≤2` ansatz inconsistent | N1 obstruction | against branchless `kernels#128` as a root-finder; not against `weft#104` |
| R1 | `DssGlideTransfer` degree balance `=` `δ²(E+Φ)` | refused | different type |
| R2 | ADE trinity prose, chord diagrams `↔` Zorn, KAN `↔` weft, `J±`/`St` `↔` signed trees | refused | no typed map |
| R3 | Picard–Lefschetz `=` `C69` | refused | isoperimetric coefficient ≠ vanishing-cycle reflection |
| R4 | Borel prognostics `↔` Vassiliev `TC` or braid cohomology | refused | preorder-by-measures vs a branched cover. The 5-atom Farkas witness is linear-inequality infeasibility |

Neon’s recommendation to escalate Arnold+Vassiliev as a single `ESCALATE_TO_PROVER` package overstates A2 and bundles refused lines. The pieces worth a later prover pass are A3 (quadratic form) and A7–A8 (A2 germ, Galois obstruction), each as its own statement. A2 stays on hold until someone writes the monodromy as a matrix over `Q`.
