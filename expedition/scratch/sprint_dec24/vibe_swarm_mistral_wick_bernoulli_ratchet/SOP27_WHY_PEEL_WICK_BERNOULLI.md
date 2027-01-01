# SOP27_WHY_PEEL_WICK_BERNOULLI.md

Recursive why-peel of the Wick–Bernoulli ratchet unification claims, using the four-stage
False-Bedrock Sieve (**T1** concrete prototype → **T2** representation change → **T3**
false-bedrock trap / counterexample → **T4** sharp stopping criterion + explicit
`NO_FORCED_LINK`). Every finite witness below is verified in exact `int`/`Fraction`
arithmetic by `verify_wick_bernoulli_independent.py` (1226 checks, 1058 matched nulls,
0 failures, 3-mode byte-identical, 0 B stderr, PYCACHE=0).

---

## Peel 1: Why did the kernel factorization look like a unification of the viscous threshold?

- **Why 1:** Because the one-pass norm threshold of the sheared damper
  `R = U^-1 D U` (`U = [[1,s],[0,1]]`, `D = diag(r,t)`) is the rational expression
  `s^2 > (1-r^2)(1-t^2)/(r-t)^2`, and under exponential rates `r = e^{-l1 nu}`,
  `t = e^{-l2 nu}` this rational expression *becomes* the hyperbolic ratio
  `sinh(a)sinh(b)/sinh^2(c)` — an exact formal-series identity (verified through `nu^12`).
- **Why 2:** Because `sinh(u)/u = 1/sqrt(K(-1;u))` with `K(-1;u) = u^2/sinh^2(u)`, so the
  hyperbolic ratio re-expresses as `[4 l1 l2/(l2-l1)^2] * K(-1;c)/sqrt(K(-1;a)K(-1;b))` —
  a purely even Bernoulli series in `nu` whose `nu^2` and `nu^4` coefficients are the
  circulated polynomial identities (both verified exactly as polynomial identities in
  `(l1,l2)`).
- **Why 3:** Because the two-pass threshold `e^{(l2-l1)nu} sinh(2a)sinh(2b)/sinh^2(c)` has
  the SAME `nu->0` limit `16 l1 l2/(l2-l1)^2` as the circulated prefactor — inviting the
  hybrid formula that pairs the two-pass limit with the one-pass K-args.

### T1–T4 False-Bedrock Sieve (Peel 1)
- **T1 (Prototype):** exact rational boundary `r=3/5, t=5/13 → |s| = 24/7`
  (`(1-r^2)(1-t^2)/(r-t)^2 = 576/49`, `p(1) = 0` exactly at `s = 24/7`, sign flips at
  `24/7 +/- 1/100`); kernel literals `K(-1;u) = 1 - u^2/3 + u^4/15 - 2u^6/189 + u^8/675
  - 2u^10/10395 + 1382u^12/58046625` by two independent methods.
- **T2 (Representation Change):** rational `(r,t,s)` grid → exponential rates
  `e^{-l_i nu}` (exact formal series) → `K(-1;u)` Bernoulli kernel series in `w = u^2` →
  symbolic polynomial-coefficient series `S(nu)` in `(l1,l2)`, cross-validated against an
  independent numeric `Fraction` route on a 7-point grid.
- **T3 (False-Bedrock Traps Killed):**
  1. *"The circulated `s_crit^2 = [16 l1 l2/(l2-l1)^2]·K(-1;c)/sqrt(K(-1;a)K(-1;b))` is the
     exact threshold."* **FALSE under the standard normalization:** it equals exactly 4x the
     true one-pass threshold (series identity verified at multiple rate pairs); at the T1
     boundary it predicts `|s| = 48/7` where `p(1) = -6912/4225 < 0` (already expansive).
     Correct only under an explicitly doubled shear `U = [[1,s/2],[0,1]]`.
  2. *"The same formula covers the two-pass map `R = U^-1 D U D`."* **FALSE:** the exact
     two-pass threshold carries `e^{(l2-l1)nu}` and K-args `2a, 2b`; first difference at
     `nu^1` (at `(1,2)`: 0 vs 32). The circulated formula is a limit-hybrid, not a threshold.
  3. *"All series coefficients share one sign."* **FALSE:** the `nu^4` coefficient is
     `+4/9` at `(1,3)` and `-9849/80` at `(1,20)`.
- **T4 (Stopping Criterion):** the kernel factorization is exact ONLY as
  `T(nu) = [4 l1 l2/(l2-l1)^2]·S(nu)` for the one-pass norm threshold under
  `U = [[1,s],[0,1]]`; any other prefactor requires an explicitly stated normalization.
  **`NO_FORCED_LINK`** from this formal identity to any physical damping/PDE claim.

---

## Peel 2: Why did the dwell-window and spectral laws look stronger than they are?

- **Why 1:** Because the frame-dwell `M_k = R^k D^k` gain condition
  `B_k^2 > (1-A_k^2)(1-C_k^2)` is a rational inequality in `k`, so whole window patterns are
  decidable exactly on rational grids — and the `v=99/100, r=v^9, t=v, s=4/3` bandpass window
  (safe `1..3`, expansive `4..17`, safe `18..40`) is real and confirmed by two routes.
- **Why 2:** Because the spectral test `rho(RD) > 1 iff |tr| > 1 + det` with
  `tr(RD) = r^2+t^2+b(r-t)^2` (`b = U12*U21`) makes `g_crit` an exact threshold — but on `b`,
  not on the shear `s` (pure shear has `b = 0`).
- **Why 3:** Because grid searches are cheap, "no counterexample found" masquerades as
  "theorem proven" for infinite tails (`k >= 18`, all configs, all `d`).

### T1–T4 False-Bedrock Sieve (Peel 2)
- **T1 (Prototype):** the confirmed bandpass window `k_min = 4, k_max = 17` at
  `v = 99/100` (exact, two independent routes); forward-order null `k = 1..60`.
- **T2 (Representation Change):** from per-`k` rational inequalities to pattern-level claims
  (monotone / unimodal / multi-band) over exact grids; from `b`-threshold spectral law to
  shear-parameter claims.
- **T3 (False-Bedrock Traps Killed):**
  1. *"`g_crit` is the shear spectral threshold."* **FALSE:** pure shear has `b = 0` and
     two-pass `rho <= 1` always (grid-verified nulls); `g_crit` thresholds `b = U12*U21`
     for general det-1 `U` only, and equals the one-pass NORM threshold (circulated
     `s_crit^2 / 4`).
  2. *"Safe at `k = 18..40` proves safe for all `k >= 18`."* **FALSE as stated:** grid
     evidence only; a unimodality proof is required for the infinite tail.
  3. *"No multi-band window on 80 configs proves unimodality."* **FALSE as stated:**
     supported on grid only; single-pass monotone-safe likewise grid-supported only
     (20 configs x `k=1..12`, no counterexample found).
- **T4 (Stopping Criterion):** exact rational window boundaries (`k_min`, `k_max`) are
  machine-decidable per configuration; universal window laws (all `k`, all configs, all
  `d >= 3`) are NOT established by grids. **`NO_FORCED_LINK`** from finite-`k` exact windows
  to asymptotic/physical stability claims.

---

## Peel 3: Why does the Wick rotation look like a physical duality?

- **Why 1:** Because `K(+1;u) = u^2/sin^2(u)` is the exact alternating dual
  `K(+1;w) = K(-1;-w)` (verified coefficient-wise through `u^12`), so every formal identity
  for `K(-1)` has a formal twin for `K(+1)`.
- **Why 2:** Because on the unit circle the sheared map amplifies in norm for EVERY `s != 0`
  (`||R e_2||^2 = 1 + 4s^2/65` with Gaussian-rational eigenvalues, exact) while
  `rho(R) = 1` — the viscous safe window collapses, which feels like "resonance".
- **Why 3:** Because formal series around `u = 0` cannot see the poles at `u = n*pi`
  (radius of convergence `pi`), so "periodic pole structure" is invisible to the exact
  machinery that verified everything else.

### T1–T4 False-Bedrock Sieve (Peel 3)
- **T1 (Prototype):** `(sin u/u)^2 K(+1;u) = 1` through `u^12`; `|z1-z2|^2 = 4/65` exactly for
  `z1 = (3+4i)/5, z2 = (5+12i)/13`; `||R e_2||^2 = 1 + 4s^2/65 > 1` for `s^2 in
  {1/100, 1/10^6, 16/9}`.
- **T2 (Representation Change):** real viscous damping (`sinh`, even series, collapsing
  window) → unitary/oscillatory dual (`sin`, alternating series, always-amplifying norm).
- **T3 (False-Bedrock Traps Killed):**
  1. *"The Wick dual's formal identities imply physical Floquet resonance / quantum
     dynamics."* **FALSE — `NO_FORCED_LINK`:** all verified dual facts are formal series or
     finite-matrix identities; the poles at `u = n*pi` are invisible to the formal series.
  2. *"Norm amplification for all `s != 0` means spectral instability."* **FALSE:**
     `rho(R) = 1` exactly on the unitary dual (triangular with unit-modulus diagonal);
     norm gain and spectral radius remain distinct exactly as in the viscous case.
- **T4 (Stopping Criterion):** the Wick rotation is an exact ALGEBRAIC duality of formal
  series (`u → iu` maps `K(-1)` to `K(+1)` coefficient-wise) and nothing more; physical
  interpretation requires independent physical argument, which is explicitly out of scope.

---

## Net position after the sieve

What survives: the kernel series, the bridge identities, the ratio-series coefficients
(`nu^2`, `nu^4` and the new `nu^6..nu^12` values), the exact d=2 gain/spectral criteria, the
confirmed `v=99/100` bandpass window, and the algebraic Wick alternation — all exact, all
machine-verified. What does not survive: the circulated prefactor 16 (4x too large in `s^2`
under the standard normalization), any reading of the circulated formula as a two-pass
threshold, uniform-sign claims on coefficients, `g_crit` as a shear threshold, and any
grid-supported universal window law stated as proven. Everything verified here is a formal
series or finite exact-rational matrix fact with **`NO_FORCED_LINK`** to physical PDE,
quantum, or Fluids dynamics.
