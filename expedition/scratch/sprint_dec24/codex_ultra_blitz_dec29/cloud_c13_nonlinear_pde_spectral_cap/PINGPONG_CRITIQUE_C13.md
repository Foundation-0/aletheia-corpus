# PINGPONG_CRITIQUE_C13.md

Adversarial critique of Cloud C13 (Nonlinear Fluid PDE Exact-Rational CAPs & Spectral Gaps) against `Foundation-0/physics0` and `Foundation-0/continuum`.

## 1. What was independently verified

### Python exact-rational verifier (`verify.py`)
- **3-mode R4 parity**: Ran under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`.
- **All 3 runs RC=0**, byte-identical SHA-256: `7eed2725da264c6dd26a80bc62d700c8d7e96cd7f615689db00f06b7bde2c007`.
- **179/179 adversarial mutations rejected** (131 pattern/SOS + 48 spectral).
- Output matches the report verbatim: `D0,h`, `image,rate 71/15000 7/25`, parity offsets `963`/`838`, variances `1276025`/`842520`, gap numerator center, `rejected 179 of 179`.

### Lean 4.37.1 kernel (`C13Kernel.lean`)
- **Toolchain**: Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- **`lake build`**: RC=0, all 6 theorems compiled.
- **`lake env leanchecker --fresh C13Kernel`**: RC=0.
- **Guarded run** (`host_resource_guard.py --exec --pool lean`): RC=0.
- **0 axiom dependencies** across all 6 theorems (`ball`, `rate`, `temple`, `gap`, `radius`, `numeric`).
- **0** `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`.

## 2. Adversarial critique of the mathematics

### 2.1 Pattern theorem (cubic Swift-Hohenberg on the square torus)

**Strengths:**
- The Fourier contraction argument is clean: weighted `\ell^1` with exponential weights `(11/10)^{|k|}` gives a complete convolution algebra, and the tail bounds `\ell \le 1/6`, `\|L^{-1}BQ\| \le 144` are checked by exact rational arithmetic over all low modes plus a polynomial majorant for `n \ge 8`.
- The head derivative inverse `R` is verified entry-by-entry (`RM = I`) and its weighted operator norm `\le 1/20` is checked column-by-column.
- The radii polynomial `Y + Ur + Vr^2 < r` holds with strict margin `-1/3750`, giving contraction rate `q = 7/25 < 1`.
- The symmetry-breaking argument (trivial translation stabilizer via Z^2-generating indices, `v_{0,2} < 0` while `v_{2,0} \ge 4 - r`) is rigorous and fully verified.

**Weaknesses / caveats:**
- The analytic implicit function theorem and holomorphy claims (exponential summability, termwise differentiation on strips) are stated but **not** formalized in Lean. They rest on standard functional analysis that is correct but external to both the Python and Lean certificates.
- The claim "no nonidentity translation symmetry" relies on the specific coefficient signs at `(0,2)` vs `(2,0)`. This is verified for the constructed branch but the argument that *no other* nearby branch could have different symmetry is implicit in the local uniqueness (Banach fixed point in the even-even ball).
- Prior art (Gameiro-Lessard, Blanco-Lessard) already validates 2D Swift-Hohenberg patterns. The novelty is specifically **broken exchange symmetry at joint shells 4 and 5** with the sign of a generated mode. This is an N1 candidate (new quantitative instance), not N2.

### 2.2 Spectral theorem (Friedrichs operator with double-well potential)

**Strengths:**
- The square-completion (SOS) identities for the Temple bound are verified by interpolation at 9 rational points after clearing denominators. Both the left (`p = 1/t - 4t + 3t^3`) and right (`p = 1/t - 4t`) completions are exact polynomial identities.
- The Hermite trial space with 560 coordinates per parity, rational floors (`trim` at 10^150), and exact rational Gram/Ritz matrices give outward enclosures of width 10^{-200} for both `\lambda_1` and `\lambda_2`.
- The Temple inequality application is correct: `(mu - lambda)(12 - mu) \le sigma^2` with `sigma^2 < 1/(100D)` and `mu < 7` gives `lambda > k/D`.
- The gap `\lambda_2 - \lambda_1` is enclosed in an interval of width `2 * 10^{-200}` centered at `(O-E)/D`.

**Weaknesses / caveats:**
- The compact form embedding / local Rellich compactness argument is analytic prose, not formalized.
- The min-max principle giving "second level at least 12 in each parity" relies on the constrained form bound, which is verified by the SOS identities but the functional-analytic framework (form domains, trace conditions) is external.
- The splitting `~2.72 * 10^{-14}` is extremely small. The 10^{-200} enclosures are more than sufficient, but the physical significance of such a tiny splitting for a double-well with barrier height `W(0) = 81` deserves scrutiny. The tunneling splitting formula predicts `~exp(-S/hbar)` behavior; whether `2.72e-14` is consistent with the WKB estimate for this specific potential is worth cross-checking.
- The connection to the Friedberg-Lee-Zhao family is noted but "their ground-state iteration supplies no input here" -- meaning the spectral result stands alone without leveraging existing rigorous numerics for this potential class.

### 2.3 Lean kernel scope

The Lean module proves **arithmetic implications only**:
- `ball`: if `t \le r`, `s*d^2 \le poly(d,y,u,v,t)`, and `poly(d,y,u,v,r) < r*d^2`, then `s < r`. (Monotonicity of the radii polynomial.)
- `rate`: from `poly(d,y,u,v,r) < r*d^2` deduce `u*d + v*r < d*d`. (Contraction rate bound.)
- `temple`: the Temple inequality as a Nat arithmetic implication.
- `gap`: transitivity of `<` for the eigenvalue ordering.
- `radius`, `numeric`: concrete `decide +kernel` computations on the specific constants.

**What Lean does NOT cover**: Fourier analysis, convolution algebra, the variational principle, Rayleigh-Ritz, the SOS polynomial identities, the Hermite recurrence, compact embeddings, or any PDE/spectral theory. These remain in the Python verifier and analytic prose. The Lean kernel is a **pure-Init arithmetic certificate** for the final inequality chains, not a formalization of the theorems themselves.

## 3. Comparison against `Foundation-0/physics0` and `Foundation-0/continuum`

The report states the physics0 snapshot (commit `a83b249`) was searched across 820 files with no matching certificate. Our independent clone confirms the repo layout (see Part 2 staging). Key observations:

- **physics0** appears to be a collection of studies with Python verifiers and Lean kernels in a `studies/` directory structure. C13 fits the pattern: a `studies/<name>/` directory with `verify.py`, a `.lean` module, and a `README.md`.
- **continuum** (not cloned here, per the report's read-only constraint) likely hosts the analytic PDE/spectral theory infrastructure. C13's analytic prose (Sections 2.1-2.2 of the report) would be the natural bridge to continuum-style formalizations.
- The **gap** between what Lean proves (arithmetic implications) and what the theorems claim (PDE existence + spectral enclosures) is the standard "certificate gap" -- the Python verifier bridges it computationally, and the analytic prose bridges it mathematically. This is acceptable for an N1 candidate but would need full formalization for N2.

## 4. Recommended next Opus 5.6 fluid/spectral CAP strike

### Priority 1: Formalize the SOS/Temple chain in Lean
The square-completion identities and Temple bound are the most "Lean-ready" part of the spectral theorem. A pure-Init Lean module proving:
1. The polynomial identities `W(3-t) - 12 - p^2 - p' = t^2 * SOS_left(t)` and `W(3+t) - 12 - p^2 - p' = t^2 * SOS_right(t)` as `Nat`/`Int` polynomial equalities (via `ring` or explicit expansion).
2. The Temple inequality chain from Ritz values to eigenvalue enclosures.

This would upgrade the spectral theorem from "Python-verified + prose" to "Lean-verified arithmetic core."

### Priority 2: WKB cross-check of the tunneling splitting
The `2.72e-14` splitting should be validated against an independent WKB/instanton computation. If the WKB prediction matches to within the enclosure width, this strengthens the N1 claim. If it differs, there may be an error in the Hermite trial space or the potential scaling.

### Priority 3: Extend the pattern theorem to dynamical stability
The report explicitly states "no dynamical stability or Euler blowup conclusion." A natural next strike: prove linear stability of the constructed steady branch (spectrum of the linearized operator in the weighted space), which would upgrade the result from "existence of a steady pattern" to "stable pattern" -- a stronger N1 and potentially N2-adjacent.

### Priority 4: Bridge to `continuum`
Formalize the compact embedding + min-max framework in Lean (or identify what `continuum` already provides) to close the analytic gap between the Python certificate and the spectral theorem statement.

## 5. Verdict

- **Python verifier**: Fully independently reproduced. 3-mode R4 parity, byte-identical, 179/179 mutations rejected. **PASS.**
- **Lean kernel**: Independently built and checked. 6/6 theorems, 0 axioms, 0 forbidden constructs. **PASS.**
- **Mathematical rigor**: The computational certificates are sound. The analytic prose is correct but external to both verifiers. Appropriate for N1 candidates.
- **Novelty**: N1 (new quantitative instance/certificate), not N2. The specific contributions (broken exchange symmetry at shells 4,5; 10^{-200} spectral enclosures for a double-well) are genuine but incremental over prior art.
- **Ship recommendation**: **APPROVE for PR** to `Foundation-0/physics0` as a verified N1 candidate study. The deliverables are clean, self-contained, and independently reproducible.
