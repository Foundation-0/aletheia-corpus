# CLOUD20 — Exact Cohn-Elkies / Delsarte Dual Bounds & Algebraic Spherical Codes on S^{d-1} (d = 4..16)

You are a frontier discrete geometer and harmonic analyst executing on Codex Cloud.

## Mission
Attack two classic open frontiers in Euclidean sphere packing and spherical codes using exact rational / algebraic-number-field arithmetic (`Q`, `Q(sqrt 2)`, `Q(sqrt 3)`, `Q(sqrt 5)`, exact Gegenbauer / Laguerre polynomials, exact Sturm-chain / sum-of-squares positivity certificates):
1. **Part A — New Explicit Algebraic Spherical Codes on `S^3, S^4, S^5, S^6, S^7, S^8`:**
   - Check published Cohn–Woo / Sloane–Hardin–Smith spherical code tables `A(d, \theta)` (`S^{d-1}`, exact max inner product `t = \cos \theta`).
   - Construct explicit algebraic spherical codes (via root lattices `D_4, E_6, E_7, E_8`, Barnes-Wall, cyclotomic/icosahedral/quaternion orbits, layer-stacking with exact algebraic radii, and exact rational/quadratic-field perturbation optimization) that **STRICTLY BEAT** published lower bounds on `A(d, \theta)` OR provide exact certified zero-float algebraic realizations of previously floating-point-only records!
2. **Part B — Exact Rational/Algebraic Delsarte / Cohn–Elkies Dual Upper-Bound Certificates:**
   - Construct exact rational Gegenbauer polynomials `f(t) = \sum_{k=0}^m c_k C_k^{(\lambda)}(t)` (verified strictly non-negative on `[-1, s]` via exact rational SOS / Sturm-sequence certificates, `c_0 > 0`, `c_k >= 0`) for kissing numbers `\tau_d` (`d = 5..16`) or spherical codes `A(d, \theta)`, AND/OR exact Cohn–Elkies radial Schwartz functions `g(r) = P(r^2) e^{-\pi r^2}` with exact rational polynomial coefficients tightening or certifying sphere-packing upper bounds in `d = 4, 5, 6, 7, 12`!
   - Also investigate **energy-minimizing / universally optimal** configurations (Thomson / Riesz s-energy) with exact Delsarte LP lower bounds!

## Strict Verification & Self-Contained Output
- Run exact `fractions.Fraction` / `SymPy` / integer polynomial arithmetic scripts inside your Cloud container verifying EVERY norm, EVERY pairwise inner product, EVERY Sturm/SOS positivity certificate, and EVERY dual LP bound with ZERO floating-point tolerance!
- Be 100% honest about novelty: clearly separate strict new table records from exact algebraic certifications of prior float records or tight baselines.
- Embed ALL exact coordinates/polynomial coefficients, exact mathematical proofs, standalone Python verification script, and ready-to-compile `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) verification code directly in your final markdown output!
