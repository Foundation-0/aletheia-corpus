Adds an exact rational row-Lipschitz Krawczyk certifier for ACI 440.2R-17 Chapter 10 CFRP-strengthened rectangular beam flexural equilibrium under `studies/row-lipschitz-krawczyk-cert/`, with an independent pure ISO C11 oracle, a float64 solver comparison, 27 semantic mutation tests, and a CI hook in `tests/test_row_lipschitz_krawczyk.py`.

## Motivation

Standard floating-point solvers (`bisection`, Newton-Raphson, Secant) typically find an accurate neutral-axis depth on smooth interior beams, yet they return no proof that a root exists inside an interval, that the root is unique there, or that the calculation stayed on the right side of a piecewise material boundary. In ACI 440.2R-17 flexure, those boundaries control concrete crushing against FRP debonding, tension steel yielding, compression steel yielding, and the ductility transition at $\varepsilon_s = 0.005$ where $\phi$ drops below $0.90$.

## Method

Lifting the governing equations to the dimensionless state $u = (c/d_f,\; \kappa d_f/\varepsilon_{cu},\; \varepsilon_c/\varepsilon_{cu},\; \alpha_1 \beta_1)$ turns every smooth constitutive regime (singly or doubly reinforced, with arbitrary compression steel $A'_s$ at depth $d'$) into four exact polynomial equations of degree at most two. Because the Hessians are constant on every smooth branch, the exact rational row-Lipschitz Krawczyk operator from `Foundation-0/rigid-realizations` applies directly over $\mathbb{Q}$, carrying irrational ACI debonding strains $\varepsilon_{fd}$ via exact `isqrt` brackets at dyadic scale $2^{-64}$ and additive slack $\eta = (\Delta_L, 0, 0, k_{tf}\Delta_L)$.

Where an equilibrium root sits on a piecewise regime kink, the certifier refuses smooth certification (`CERTIFIED_SMOOTH`), emits `KINK_STRADDLING`, computes the Clarke-hull Jacobian mismatch $q_{\mathrm{Clarke}} > 1$, certifies both one-sided smooth branch extensions with $\kappa < 1$, and verifies exact rational equilibrium sign bracketing across the kink.

## Key Results

- **12 structural benchmarks (`certificate.txt`, `SHA-256 = 54ba660e2cc9b2a44f0739c1299d599ed120f22598f61f147d2022d59017c695`):**
  - 9 smooth interior sections (`01` through `08`, plus `12`) certified with $\kappa_{\max} \in [4.60 \times 10^{-14},\; 2.01 \times 10^{-13}]$ and strict box-interior regime margins.
  - 3 exact regime-kink sections (`09` debond/crush, `10` tension steel yield, `11` compression steel yield) flagged `KINK_STRADDLING` with $q_{\mathrm{Clarke}} \in \{8.15, 3.35, 1.40\} > 1$, verified exact sign changes at $c \pm 2^{-20}$, and certified one-sided extensions.
  - Section `12` ($\varepsilon_{bi} = 0.0014375 - 3 \times 10^{-20}$) sits below half a binary64 ULP from the $\varepsilon_s = 0.005$ boundary: binary64 Newton, Secant, and `src/flexure440.py` all classify it as `tension` ($\phi = 0.90$), whereas exact rational certification proves $\varepsilon_s < 0.005$ and $\phi < 0.90$ (`transition`).
  - On kink section `09`, two binary64 Newton runs from standard initial guesses both finish with zero residual yet report opposite failure modes (`debonding` vs `crushing`) with no warning.
- **65 matched 4D quadratic null systems:** 50/50 well-conditioned positive systems certified with ground-truth root containment; 15/15 negative controls rejected (5 inflated-radius $\kappa \ge 1$, 5 near-singular $\kappa \ge 1$, 5 displaced-centre $\kappa < 1, \rho \ge r$).

## Independent Verification

- **Five-way byte-identical SHA-256 parity (`0 B` stderr):** `krawczyk_cert.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`, plus `certify.c` compiled under ISO C11 `-O3 -Wall -Wextra -Werror -pedantic` and under `-O1 -g -fsanitize=address,undefined` (zero floats, zero `<math.h>`, zero `malloc`, built-in FIPS 180-4 SHA-256).
- **Semantic mutation testing:** 27/27 non-tautological mutations killed under `-I -O -B` (12 API-level mathematical checks plus 15 certificate-tamper checks verified to fail in both Python and C11 `--verify`).
- **Locked checker untouched:** zero edits to `src/`, `tracks/track-1/`, `results/`, `certificates/`, or `commitment/`. `make verify` and `make certificates` both pass cleanly.

## Scope Limits

These checks certify exact rational solutions and contraction enclosures of the ACI 440.2R-17 Chapter 10 rectangular-section equations for the benchmark suite and null controls. They do not validate the empirical ACI debonding expression against physical tests, extend to T-beams or shear/anchorage failures, or certify any field-constructed member.
