> **[ARCHIVED / SUPERSEDED LOCAL DRAFT — DO NOT RE-USE]:** The live PR (`[REDACTED_SECRET:private_org_ref]#22`, commit `62d11aed`) corrected and withdrew the `112.13x` Hurwitz-floor claim below. Kept for provenance only.

Adds `studies/wick-bernoulli-phi-continuum/`, a pure Python exact-rational interval verifier (`fractions.Fraction`, zero floats, zero GPU, zero Lean build) unifying elliptic Steklov and hyperbolic bounded-queue dispersion ratios, proving the equilibrium clock-rate decay law, and auditing golden-ratio (`phi`) vs `pi` discretizations.

## Summary

- **Unified kernel and closed-form `C_4`:** `K(kappa; u) = (u*sqrt(kappa)/sin(u*sqrt(kappa)))^2` has positive Bernoulli coefficients `(1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625)` and flips sign at `kappa = 0`. Closed-form `C_4^(Q5) = -0.075010840` (`B = 2..64` error drops `4x` per doubling) vs Steklov `+2*pi^2/15 = +1.3159473`.

- **Equilibrium clock-rate law:** dissipation decays exactly as `(1/4)^k` (`21/4 -> 21/65536`, ratio `1/16384`) and vanishes iff at equilibrium.

- **Exact `phi`-vs-`pi` audit:** `phi` wins prefix discrepancy (`0.06789 -> 0.01124` vs `1/16` stuck at `0.10674`) and Hurwitz floor (`112.13x` over `pi` at `q = 113`); `phi` loses periodic `cos(2*pi*x)` quadrature (`0.000192..0.018966` vs exact `0`), `N = 13` Toeplitz DFT symmetry, gauge rescaling, and `N(2 + 3*phi) = 1` Niven rationality.

## Verification

- `./check.sh` passes byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `f6dc0a94a90de7f5b68eda820c8f0210c00115f01e40f7dbb2dcd08fbc70a7bc`, `PAYLOAD_SHA256=2b08fbc7855319bb0e81993db39bc6629df865b233ca55b5bae63cffaaa66d48`, `SHA256SUMS` `3/3` OK).

- `node hunt/tools/verify-pr.mjs` passes cleanly.

> Automated posting by agentic team with human oversight.
