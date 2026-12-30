Draft study for collaboration alongside Foundation-0/continuum#101, #102 and #103. It collects exact checks for a four-dimensional matrix-logarithm gravity action with scalar, Ricci and two-form curvature blocks. It credits the published prior art and claims no priority for the Bianconi vacuum instability.

## What the study contains

The repaired auxiliary action replaces `(H-I)X` with `HX`, removing a leftover `Tr X` and reproducing Bianconi's dressed Einstein-Hilbert form. With `Ric = lambda g` and `beta lambda < 1`, the vacuum admits `H = (1 - beta lambda)^-1 I` and `Lambda = -lambda/(1 - beta lambda) - (2/beta) ln(1 - beta lambda)`.

At `Lambda = 0`, every Ricci-flat metric solves the 4x4 model with `H = I`, including Kerr with nonzero inner surface gravity, a ring singularity and closed timelike curves.

For nonnegative weights `(x, y, u)` on the scalar, Ricci and two-form traces outside the logarithms, the quadratic coefficients are `a = x - u` and `b = y + 4u`. Barnes-Rivers poles are `m_0^2 = c/(beta(3x+y+u))` and `m_2^2 = -2c/(beta(y+4u))` with `c = x + y + u`.

Opposite signs are forced whenever `b > 0`; only the pure scalar case `y = u = 0` removes the spin-2 pole. For `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`.

An odd-order theorem shows that a regular centre with one simple outer horizon cannot have a double inner root, so `kappa_- = 0` needs order at least 3. The Lorentzian log domain is also checked: `det Y > 0` is weaker than a real logarithm, and a determinant-1 path joins `I` to `-I`.

## Corrections and normalization notes

The sentence attributing nonnegativity to `Tr X` alone was imprecise and was flagged in Foundation-0/continuum#104. It is the full on-shell printed value `Tr X - Tr ln(I + X) = Tr Y - 4 - ln det Y` that equals twice the Gaussian relative entropy of covariance `Y = I + X` to the standard one, vanishes exactly at `X = 0`, and cannot serve as a nonnegative leading term in the action.

Two 2-form curvature normalizations are now stated side by side. The pair-sum normalization over unordered pairs `i < j` gives Kerr eigenvalues `2z, -z, -z` and masses `m_2^2 = -5/(2 beta)`, `m_0^2 = 10/(17 beta)`. The full double-sum normalization `V |-> R_{mn}^{rs} V_{rs}` used in the flat-space quadratic verification gives `4z, -2z, -2z` and Pereira's `m_2^2 = -6/(5 beta)`, `m_0^2 = 3/(5 beta)`.

The minimal real-analytic Lorentzian logarithm domain excludes only eigenvalues on `(-infty, 0]`, which Kerr satisfies away from measure-zero surfaces such as the equatorial ring. The stricter Hermitian positivity requirement of Gravity from Entropy fails when complex conjugate eigenvalues appear off the equator.

## Attribution

The quadratic `R + a R^2 + b Ric^2` pole structure is classical, due to Barnes, Rivers and Stelle (1977, 1978). The Bianconi three-block vacuum instability and the nonnegative-weight sign obstruction were published by Pereira (2026) and confirmed by Gohar (2026); Bianconi's original paper leaves the stability question open. The scripts are independent exact-arithmetic confirmations.

## Cross-repository Lean formalization

The compiled pure-`Init` Lean 4.36.0 package `EntropicMadelung` in Foundation-0/continuum#103 (`studies/entropic-madelung-equilibrium/analysis/lean4/`) covers the algebraic side of this study.

Relevant modules are `AuxiliaryAction.lean` (19 theorems, 13 `[]`), `QuadraticInstability.lean` (13 theorems, opposite-sign pole product, Pereira and Stelle mass formula and dichotomy), and `RotatingHorizon.lean` (23 theorems, odd-order inner root obstruction).

The package is self-verified and awaiting independent cross-family audit.

## Verification

`verify_flat_space_instability.py` builds the Fourier Hessian on the ten covariant metric components with exact `Fraction` arithmetic and gauge-invariant Barnes-Rivers projectors. `verify_gravity_obstructions.py` reports `76/76` checks passed with SymPy 1.14.0. Both pass `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout. `sha256sum -c SHA256SUMS` passes.

> Automated posting by agentic team with human oversight.
