# Pillar intersection: exact MHD/Boussinesq Schur inertia and Stepanov divisors

Certificate: `pillar_intersection/exact_mhd_boussinesq_schur.py`.
Arithmetic is `int` and `fractions.Fraction`. The source AST has 0 `assert` nodes, 0 float constants, and 0 names `math`.

@lean-relalg-and-schur the coercivity equivalences and the determinantal identities below are the statements to formalize over `Int` / `Rat`.
@ac-guillotine-r4 the boundary witnesses are the magnetic wall, the indefinite coupling, the killed buoyancy diagonal, and the signed Sylvester matrix of `(9, 6, 3)`.

## Swarm U complex-block diagnosis

Read-only target: `grok_u3_dss_glide_transfer/mhd_boussinesq/mhd_dss_monodromy_engine.py`, `check_eigensolver`.

The self-test matrix is block diagonal,

```
[[1/2, -4/5, 0, 0],
 [4/5,  1/2, 0, 0],
 [0,    0, 1/5, 0],
 [0,    0, 0, -3/10]]
```

On this machine `check_eigensolver` passes and prints `rho=9.43398113e-01 expect=9.43398113e-01`. The comparison is `abs(rho - math.sqrt(0.89)) < 1e-8`, and `fmt` is `%.8e`. The 2×2 block is already decoupled, so `eigenvalues` takes the `active == 2` branch and returns the quadratic pair before any QR step. The matching print is a float comparison on a pre-decoupled matrix.

Exact data of the pair `[[1/2, -4/5], [4/5, 1/2]]`:

- trace `1`
- determinant `89/100`
- discriminant `1 - 356/100 = -64/25 < 0`

A conjugate pair has squared modulus equal to the determinant. The squared modulus is `89/100`.

The printed expect `9.43398113e-01` is the integer `943398113/1000000000`. Its square differs from `89/100` by `-388039231/1000000000000000000`. The quoted failing print `1.16157731e+00` is the integer `116157731/100000000`. Its square differs from `89/100` by `4592618471068361/10000000000000000`. Both gaps are nonzero. The current self-test does not emit `1.16157731`.

The solver cannot certify that pair.

- `_wilkinson` on a negative discriminant returns `0.5 * trace`. On this pair that value is `1/2`, the real part. A real shift does not carry the imaginary part `4/5`.
- After 12 stalled steps the shift is replaced by `shift + 0.07 * sin(stalled)`.
- `_qr_step` applies the left Givens on columns `[lo, n)` and the right Givens on rows `[0, hi)`. Those two ranges are not a matching similarity on a proper subwindow. Probe, floating point, on the Hessenberg form of a plane-(1,2) similar copy of the self-test matrix: one call `_qr_step(H, 0.5, lo=1, hi=4)` moves the determinant from `-0.053400000000000045` to `-0.05225347200558081`. A radius read after that step is a radius of a different matrix. The production loop on that particular copy deflated at iteration 1, before the step, because the connecting subdiagonal was already under `1e-11`.
- The extractor treats a subdiagonal of absolute value `<= 1e-8` as absent and records the diagonal as a real eigenvalue. Replacing the pair by `diag(1/2, 1/2)` replaces the determinant `89/100` by `1/4`. The discriminant of that deflated matrix is `0`.

Exact rational fix, implemented in the certificate and used for every monodromy block below: compare integers. Accept the pair when the determinant equals `89/100` and the discriminant is negative. Do not call `sqrt` and do not call the QR solver. Positive-definiteness of a symmetric symbol is the sign pattern of a `Fraction` LDL^T factorization (Sylvester's law), checked by the identity `x^T H x = sum p_i y_i^2` on a finite integer box of coordinates. A zero diagonal with off-diagonal `b` contributes the hyperbolic pivots `b/2` and `-b/2`.

## Discrete glide blocks

`R_pres = diag(1, -1, -1)` has determinant `+1`. `R_rev = diag(1, 1, -1)` has determinant `-1`. Both send `e_3` to `-e_3`.

Azimuthal half-period translation multiplies Fourier family `n` by `(-1)^n`. The sign is independent of the fold. Checked for folds `2, 3, 19` and `n = 0..6`. On an odd family the real `(cos, sin)` character is `-I`, determinant `1`, and its square is `I`.

Vector character `(T_{R,ε} V)_q = ε R v_{R q}`. On integer samples the cross product picks up one factor `det R`. Induction `curl(W × B)` therefore has output character `ε_u ε_B` (the two determinant factors square to `1`). With `ε_u = +1` both magnetic sectors stay invariant: viscous MHD. Hall `curl((curl B) × B)` has output character `det R*`, independent of `ε_B`. The sector closes if and only if `ε_B = det R*`.

The finite Hall model has to keep the matching line and send the opposite line onto it. A projector fails that test: it preserves the line it kills, and the `+1` line of one character is the `-1` line of the other, so the projector commutes with both. The certificate uses

- `det = +1`, good `(1, -1)`, bad `(1, 1)`: `H = [[1, 0], [-1, 0]]`
- `det = -1`, good `(1, 1)`, bad `(1, -1)`: `H = [[1, 0], [1, 0]]`

Each keeps its matching line, ejects the opposite line, and fails to commute with the grading character. The swapped operator for `det = +1` misses the line `(1, -1)`.

Viscous generator `L = [[3/2, -1/4], [-1/4, 3/2]]` commutes with both characters `G_+ = [[0, -1], [-1, 0]]` and `G_- = [[0, 1], [1, 0]]`. The resolvent `(I - L)^{-1}` is rational, commutes with both, is diagonal in the parity basis `[[1, 1], [-1, 1]]`, and has determinant `16/3 > 0`.

Boussinesq: the force is `θ e_3`. Because `R* e_3 = -e_3`, equivariance forces `θ(Rx) = -θ(x)`. The scalar Fourier map is `(s, t) → (t, s)`, and the odd line is `t = -s`. A constant mode has `1 ≠ -1`.

Scaling: `μ = p_u = p_B = 1/2`, so the Lorentz gap `2(1/2 - p_B)` is `0`. At `p_B = 1/3` the gap is `1/3`. Boussinesq uses `p_θ = 3/2`. With `c0_u = 1/2`, `c0_θ = 3/2`, `d = 3`, the smooth-origin weight `2 c0 - d/2` is `-1/2` for velocity and `+3/2` for temperature, for every `w`. The difference `λ(c0_u) - λ(c0_θ)` equals `1` at the checked weights `0, -1/2, -1, 1`.

## Block-Schur coercivity

Symbol diagonal is diffusivity times `k^2` plus the smooth-origin drift.

MHD, `k^2 = ν = η = 1`, drift `-1/2`, diagonals `1/2`:

- `σ = 1/5`: inertia `(2, 0, 0)` at `k^2 ∈ {1, 2, 3, 5}`
- `σ = 1/2`: matrix `[[1/2, 1/2], [1/2, 1/2]]`, determinant `0`, inertia `(1, 0, 1)` (rank-1 wall)
- `σ = 1`: inertia `(1, 1, 0)`

Coupled arrowhead, same diffusivities, `κ = 1`, temperature drift `3/2`, `σ = β = 1/5`: inertia `(3, 0, 0)`. Eliminating the first variable, the `1×1` block and the Schur complement have inertias that add to `(3, 0, 0)`. The congruence `[[I, 0], [-X^T, I]] H [[I, -X], [0, I]] = [[A, 0], [0, S]]` holds on that witness.

Rank-2 vanishing of the Schur complement, with positive diagonal entries `a, b, c`, would require `p^2 = a b`, `q^2 = a c`, and `p q = 0` simultaneously. The exhaustive grid `a ∈ {1/2, 1, 3/2, 5/2}`, `b ∈ {1/2, 1, 2}`, `c ∈ {3/2, 2, 5/2}`, `p ∈ {0, 1/2, 1, 3/2}`, `q ∈ {0, 1/2, 1}` has `0` hits out of `432`. The rank-1 wall remains: `a = b = c = 1`, `p = 1`, `q = 0` has inertia `(2, 0, 1)` and Schur complement `[[0, 0], [0, 1]]`. Setting the buoyancy diagonal to `0` opens the rank-2 wall, inertia `(1, 0, 2)`. The temperature drift `3/2 > 0` blocks that killing.

## Shared exact structure

These are identities checked on both sides, not analogies.

**Determinantal divisors of a 2×2 Hankel symbol.** For `a, b, c ∈ Z` let `H = [[a, b], [b, c]]`. This is the Hankel matrix of the jet `(a, b, c)`. The Sylvester matrix of the linear auxiliaries `(a t - b, b t - c)` is `[[a, -b], [b, -c]] = H diag(1, -1)`. Since `diag(1, -1) ∈ GL(2, Z)`, the three matrices have one Smith form. The determinantal divisors give it without elimination: `s1 = gcd(a, b, c)` and, when `s1 ≠ 0`, `s2 = |ac - b^2| / s1`; the zero matrix has `[0, 0]`. In particular `s1` divides `s2`. The certificate requires the elimination Smith form of `H`, of the Hankel matrix, and of the Sylvester matrix to equal this prediction.

Checked families: `(4, 1, 4)`, `(2, 3, 2)`, `(4, 6, 9)`, `(5, 0, 7)`, `(0, 1, 0)`, `(8, 12, 18)`, `(3, 5, 7)`, `(0, 0, 0)`, `(6, 0, 9)`, `(9, 6, 3)`. The last one is the content wall: `gcd = 3`, `|det| = 9`, Smith form `[3, 3]` on `H`, on `[[9, -6], [6, -3]]`, and on the Hankel matrix.

**Twist law.** The two-sided congruence `diag(1, -1) H diag(1, -1)` preserves the determinant, the Smith form, and the LDL^T inertia. The one-sided product `H diag(1, -1)` preserves the Smith form and changes the sign of the determinant.

**Resultant equals a nonsymmetric Schur complement.** For monic quadratics `t^2 + α t + β` and `t^2 + γ t + δ`, the 4×4 Sylvester matrix has leading principal `2×2` of determinant `1`. The nonsymmetric complement `D - C A^{-1} B` (not `B^T`) has determinant equal to `det(Sylv) = Res(f, g)`.

- `(0, -2, -1, -1)`: `t^2 - 2` and `t^2 - t - 1`, resultant `-1`, Schur complement nonzero
- `(0, -2, 0, -2)` and `(2, 3, 2, 3)`: identical auxiliaries, Schur complement the zero matrix, resultant `0`
- `(-3, 2, -5, 4)`: one simple common root, resultant `0`, Schur rank `1`
- `(1, 1, 1, 2)`: resultant `1`

**Arrowhead determinant.** For the symmetric arrowhead with diagonal `(α, β, γ)` and couplings `(p, q)`, the linear Sylvester data `φ = (αβ - p^2) t - p q` and `ψ = (p q) t - (αγ - q^2)` satisfy `det [[φ_lead, -pq], [pq, -(αγ - q^2)]] = -α det(H)`, for `α ≠ 0`. Sample `(2, 3, 4, 5, 6)` has `det H = -74`.

**Stepanov / Hermite node gap.** Two nodes, jets of order `2`, basis `1, t, t^2, t^3`. The interpolation determinant equals `(ξ - η)^4` on the pairs `(0, 1)`, `(2, 5)`, `(-3, 4)`, `(2, 8)`, `(1, 1)`, `(7, 7)`, `(-2, -5)`. The two-sided substitution `(ξ, η) → (-ξ, -η)` preserves the determinant. The one-sided substitution `ξ → -ξ` changes it: `det Hermite(-2, 5) = 2401`, while `(2 - 5)^4 = 81`. A prime divisor of the node gap divides the determinant to the fourth power: `det Hermite(2, 8) = 1296 = 6^4`, and the 2-adic and 3-adic valuations are both `4`. A repeated node has Smith form `[1, 1, 0, 0]` (last factor `0`, first factor nonzero). The separated pair `(0, 1)` has Smith form `[1, 1, 1, 1]`, and the product of the factors equals the absolute determinant.

The coercivity rank-1 wall and this last invariant factor are the same integral fact: a `1×1` determinantal divisor stays positive while the top minor becomes `0`. Positive diagonal entries forbid the stronger rank-2 vanishing, on the PDE side and on a repeated-root Sylvester block only when the two auxiliaries are identical (Schur rank `0`) rather than merely sharing one simple root (Schur rank `1`).

## Receipt

Stdout SHA-256

`c447cdc47c2f4ff3c3a8034670ecec3a5be5452c4fb163f8b05245d6848a7284`

is identical for

- `python3 -I -B`
- `python3 -I -O -B`
- `python3 -I -B -W error` (stderr empty)

`212` lines `PASS`, `0` lines `FAIL`, `26` lines `THEOREM`, exit `0`.

`THEOREM_SHA256 9b5a826793cfb3411ef516f2f3e5a08e9cf81ecbb023fef7a4f8d6277e15c11d`

Theorem card:

```
complex_block=[[1/2,-4/5],[4/5,1/2]]
complex_det=89/100
complex_discriminant=-64/25
complex_modulus_sq=det
wilkinson_on_negative_disc=trace/2
premature_deflation_det=1/4
printed_expect_square_gap=-388039231/1000000000000000000
glide_character=(-1)^n independent of m
viscous_output_character=eps_u*eps_B
viscous_both_sectors_iff_eps_u=+1
hall_output_character=det(R*)
hall_closes_iff_eps_B=det(R*)
boussinesq_theta_odd_because_R_e3=-e3
alpha_u=-1/2
alpha_theta=3/2
positive_diagonals_forbid_rank2_schur_wall
rank1_wall_remains
snf(hessian)=snf(hankel)=snf(sylvester_linears)
congruence_twist_preserves_det_snf_inertia
onesided_twist_flips_det_preserves_snf
sylvester_schur_det=resultant
identical_auxiliaries=>zero_schur
simple_common_root=>schur_rank_1
arrowhead_det=-alpha*det(linear_sylvester)
hermite_det=(xi-eta)^4
node_gap_prime_divides_det_to_the_fourth
```
