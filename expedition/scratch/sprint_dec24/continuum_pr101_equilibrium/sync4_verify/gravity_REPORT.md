# Log-curvature vacuum stability, auxiliary action and Kerr obstructions

Draft study for collaboration alongside Foundation-0/continuum#101, #102 and #103. All algebraic claims are checked with exact symbolic or rational arithmetic. No priority is claimed for the Bianconi vacuum instability, which is already in the literature.

## 1. Setup and auxiliary-action repair

Let `g` be Lorentzian with signature `(-+++)`, `H` an invertible `g`-self-adjoint endomorphism field, `rho = u^2 >= 0`, `theta` the phase, and `X = alpha g^-1 M - beta g^-1 Ric`. The repaired action is

    S = ell^-4 integral sqrt(-g) { Tr[ln H - H + I - H X] - 2 beta Lambda },

with `M_{mu nu} = N_{mu nu} + (m^2 c^2/hbar^2) rho g_{mu nu}` and `N_{mu nu} = rho theta_mu theta_nu/hbar^2 + rho_mu rho_nu/(4 rho)`. The printed variant uses `(H-I)X`.

**Theorem 1.1.** Both variants have stationary equation `H^-1 = I + X`. On shell the repaired action gives `-Tr ln(I+X)`, while the printed one gives `Tr X - Tr ln(I+X)`. No invertible local field redefinition fixing the flat vacuum absorbs `Tr X`.

The printed value `Tr X - Tr ln(I + X) = Tr Y - 4 - ln det Y`, not `Tr X` alone, is twice the Gaussian relative entropy of covariance `Y = I + X` to the standard one. That full on-shell value is nonnegative and vanishes exactly at `X = 0`; `Tr X` by itself can be negative. Foundation-0/continuum#104 flagged this imprecise sentence.

A divergence differentiable at `0` has no linear term, so an action with a nonnegative minimum cannot have Einstein-Hilbert as its leading term. The repair agrees with equation (50) of Bianconi's Gravity from Entropy after eliminating `Theta = G^-1`.

The cosmological constant term is a separate defect. Varying a local `Lambda` in `-2 beta Lambda sqrt(-g)` forces `sqrt(-g) = 0`. Two prescriptions work: the auxiliary-volume form `(6 beta Lambda/omega)(omega - sqrt|g|)` with `omega` a constrained quantity, or the covariant addition `2 beta integral Lambda(partial_mu tau^mu - sqrt(-g))`. In both, `Lambda` multiplies only the volume and cannot cancel `Tr X`.

## 2. Field equations and exact vacuum branch

**Theorem 2.1.** The repaired action yields four Euler-Lagrange equations: `H^-1 = I + X`, `nabla_mu(rho P^{mu nu} nabla_nu theta) = 0`, and `P^{mu nu} theta_mu theta_nu/hbar^2 + (m^2 c^2/hbar^2) Tr H - rho^-1/2 nabla_mu(P^{mu nu} nabla_nu sqrt rho) = 0`.

The metric equation uses `P^{mu nu} = H^mu_lambda g^{lambda nu}` and the second-derivative tensor `D_{mu nu} = 1/2 [g_{mu nu} nabla_a nabla_b P^{ab} + Box P_{mu nu} - 2 nabla_a nabla_{(mu} P_{nu)}^a]`.

The printed action weights matter by `H - I`, so its phase and density equations vanish at `H = I`. The Bohm coefficient is `1/sqrt rho`, not `1/(2 sqrt rho)`, and `Tr(m^2 rho I) = 4 m^2 rho`, so the 4x4 sector has mass `2m`, not `m`. The metric equation is checked by direct variation in FLRW and static spherical geometries.

**Theorem 2.2 (exact vacuum branch).** Let `Ric = lambda g` with `beta lambda < 1` and `phi = 0`. Then `H = (1 - beta lambda)^-1 I` is constant, `D = 0`, and all equations hold iff

    Lambda(lambda) = -lambda/(1 - beta lambda) - (2/beta) ln(1 - beta lambda) = lambda - beta^2 lambda^3/3 + O(beta^3).

For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`. This includes Schwarzschild and Kerr.

## 3. Domain of the logarithm

**Theorem 3.1.** `det Y > 0` is strictly weaker than the existence of a real logarithm. `diag(-1,-2)` has determinant `2` and no real logarithm, because a real logarithm commutes with it and is diagonal, forcing positive exponential entries. `diag(-1,-2,1,1)` is the 4x4 case.

In Riemannian signature the component of `{det Y > 0}` connected to `I` is the positive cone. In Lorentzian signature this fails: the rotation `R(p) = [[cos p, -sin p], [sin p, cos p]]` is self-adjoint for `diag(-1,1)`, has determinant `1` for all `p`, and joins `I` to `-I` with action density `-ln det = 0`.

From `-I` one continues to `diag(-1,-1-s)` with positive determinant and no real logarithm for `s > 0`. A finite action is not a barrier, since `integral_0^1 -ln z dz = 1`.

## 4. Kerr counterexample and odd-order inner root

Let `Delta(r,a) = Delta_0(r) + a^2 Delta_2(r) + O(a^4)` and `kappa_- = Delta'(r_-)/(2(r_-^2 + a^2))`, up to sign. If `Delta` is `C^2` jointly in `r` and `s = a^2`, with `Delta_0(r_0) = 0` and `Delta_0'(r_0)` nonzero, then `r_-(a) = r_0 - a^2 Delta_2(r_0)/Delta_0'(r_0) + O(a^4)`.

The slope along that root is `Delta'(r_-(a),a) = Delta_0'(r_0) + a^2[Delta_2'(r_0) - Delta_2(r_0) Delta_0''(r_0)/Delta_0'(r_0)] + O(a^4)`, so `kappa_-(a)` stays nonzero for small `a` when `r_0 > 0`.

**Theorem 4.1 (odd-order inner root).** With `Delta(0) > 0`, `Delta > 0` at large `r`, `Delta` analytic, and only positive zeros `r_- < r_+` with `r_+` simple, the inner root has odd order. So `kappa_- = 0` needs order at least `3`, not `2`.

`Delta(0) = a^2 > 0` holds for `Delta = r^2 - 2 m(r) r + a^2` with `m` regular at `0`. A triple static root with `Delta_2(r_0)` nonzero moves by order `a^{2/3}` and becomes simple.

**Theorem 4.2 (Kerr counterexample).** In the repaired 4x4 model with `Lambda = 0`, Kerr with `0 < a < M`, `phi = 0` and `H = I` is an exact solution. Along it `Y = I`, so `det Y = 1` and the logarithm is never near its wall; `kappa_- = -sqrt(M^2 - a^2)/(2 M r_-)` is nonzero.

The ring singularity and the region `g_phiphi < 0` near it remain (`g_phiphi = -683/100` at `M = 1`, `a = 3/5`, `r = -1/10` on the equator). Kerr Ricci-flatness is checked at four rational points; in general it is the classical theorem.

Every vacuum Einstein spacetime solves the 4x4 model with `H = I`, so the model contains every vacuum inner-horizon instability unchanged. In the three-block theory Kerr is not an exact solution, because the two-form block contains the Riemann tensor.

Two normalizations of the curvature operator on 2-forms appear across these studies, so the Kerr eigenvalues must carry a label.

In the pair-sum normalization over unordered pairs `i < j`, the eigenvalues are `2z, -z, -z` and conjugates with `z = M/(r - i a cos theta)^3`; the corresponding quadratic action gives `m_2^2 = -5/(2 beta)` and `m_0^2 = 10/(17 beta)`.

In the full double-sum normalization `V |-> R_{mn}^{rs} V_{rs}` used for the quadratic flat-space verification in section 5, the eigenvalues are `4z, -2z, -2z` and conjugates, and the same quadratic action gives Pereira's `m_2^2 = -6/(5 beta)` and `m_0^2 = 3/(5 beta)`.

The eigenvalues are not real off the equator in either normalization, but that does not place Kerr outside the minimal real-analytic Lorentzian logarithm domain.

As clarified in Foundation-0/continuum#104 section 3, that minimal domain only excludes eigenvalues on `(-infty, 0]`, which Kerr satisfies away from measure-zero surfaces such as the equatorial ring where the eigenvalue winds once. The stricter Hermitian positivity requirement used by Gravity from Entropy fails whenever complex conjugate eigenvalues appear off the equator.

## 5. General 4D nonnegative-weight no-go theorem

Let `(x, y, u)` weight the scalar, Ricci and two-form traces outside the logarithms, with `c = x + y + u`. Expanding `sqrt|g| [-Tr ln(I - beta Q)]` through quadratic order about flat space gives `sqrt|g| [beta c R + (beta^2/2)(x R^2 + y Ric^2 + u Riem^2)]`.

In four dimensions the Euler density is discarded under compact-support variations, leaving `a = x - u` for `R^2` and `b = y + 4u` for `Ric^2`. The Ricci square survives even when the unweighted scalar square cancels.

With Barnes-Rivers projectors `P_0` and `P_2`, the inverse quadratic operator factors into `z[c + beta b z/2]` on spin 2 and `z[-c + beta(3a+b)z]` on spin 0, where `z = k.k`. The nonzero poles are

    m_0^2 = c / [beta (3a + b)] = c / [beta (3x + y + u)],
    m_2^2 = -2c / [beta b] = -2c / [beta (y + 4u)].

For nonnegative weights with `c > 0` and `b = y + 4u > 0`, both `b > 0` and `3a + b = 3x + y + u > 0`, so `m_0^2` and `m_2^2` have opposite signs for either sign of `beta`. For `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`; for `(0,1,0)` it gives `1/beta` and `-2/beta`.

The extra spin-2 pole has residue opposite to the massless graviton, so it is a ghost even when its squared mass is positive. For `beta > 0` it is tachyonic; for `beta < 0` the scalar is tachyonic.

The only nonnegative-weight escape from the spin-2 pole is `b = y + 4u = 0`, which forces `y = u = 0` and leaves the pure scalar trace `x > 0` with `R + x R^2`. Signed Euler weights `(1,-4,1)` remove both poles at this order and change the Einstein prefactor. Rescaling real couplings inside each logarithm squares those couplings in the quadratic terms and cannot produce the signed Euler cancellation.

## 6. Prior art and attribution

The spin decomposition and opposite-residue pole in `R + a R^2 + b Ric^2` are classical: Barnes (1965), Rivers (1964), and Stelle (1977, 1978). Bianconi's Gravity from Entropy leaves the stability question open, stating that the auxiliary-field theory might be prone to the Ostrogradsky instability and that a definitive answer would follow from further analysis.

The specific Bianconi vacuum calculation and the nonnegative-weight obstruction were published by Pereira (2026) and confirmed by Gohar (2026). Bianconi's 2026 Lambda-extension treats the weak-field linear limit without analyzing the spin-2 pole.

This study claims no priority for the instability; its contribution is a zero-shared-code exact-rational confirmation of the coefficients and the companion vacuum and Kerr obstructions.

References: [Bianconi, Gravity from entropy](https://arxiv.org/abs/2408.14391); [Pereira, Vacuum Gravity from Entropy](https://arxiv.org/abs/2607.18518); [Gohar, Gravity from generalized entropy](https://arxiv.org/abs/2610.19106); [Bianconi, Lambda-Gravity from Entropy](https://arxiv.org/abs/2610.34496); [Stelle 1977](https://doi.org/10.1103/PhysRevD.16.953); [Stelle 1978](https://doi.org/10.1007/BF00760427).

## 7. Verification and limits

`verify_flat_space_instability.py` builds the Fourier Hessian directly on the ten covariant metric components with exact `Fraction` arithmetic. It checks the gauge-invariant Barnes-Rivers bilinear table at four momenta and 100 ordered basis pairs each, ranks `5 + 1`, four gauge directions, the Euler density cancellation, and the general weight formula for seven nonnegative and two signed weight triples.

`verify_gravity_obstructions.py` reports `76/76` checks passed with SymPy 1.14.0 and exact rational arithmetic. Both scripts pass `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout. No bare asserts, no floating point, no GPU calls and no Lean tooling are used.

Limits: the projector calculations are checked at four momenta and extended analytically; the metric equation is checked by machine in FLRW and static spherical geometries; Kerr Ricci-flatness is checked at four rational points; the back-reacted matter sector with `rho` nonzero is not solved; and no Hamiltonian analysis or nonlinear endpoint of the tachyonic branch is given.
