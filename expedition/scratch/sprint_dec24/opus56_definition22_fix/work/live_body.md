Adds `studies/wick-bernoulli-phi-continuum/`, a standard-library Python verifier with exact rational arithmetic (`fractions.Fraction`, no floats, no GPU). It checks one kernel for the elliptic Steklov and hyperbolic bounded-queue dispersion ratios, and measures the golden ratio (`phi`) as a grid step against `pi`, `sqrt(2)` and uniform grids.

## Summary

- **Kernel and `C_4`:** `K(kappa; u) = (u*sqrt(kappa)/sin(u*sqrt(kappa)))^2` has positive coefficients `(1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625)`. The fourth-order constant is `C_4^(Q5) = -0.075010840`, against Steklov `+2*pi^2/15 = +1.3159473`.

- **Dissipation example:** with `(mu, L, eta) = (1/2, 3/2, 1)`, each gradient step loses exactly `(3/4)*V(x)`, which falls by `1/4` per step and is zero only at the minimum.

- **Small divisors:** the smallest `q*||q*phi||` is `1/phi^2 = 0.381966`, at `q = 1`. This is not the Hurwitz constant `1/sqrt(5)`, which is the limit inferior. The ratio to `pi` is `6.16x` up to `q = 112` and `112.13x` at `q = 113`, because of `355/113`. The ratio to `sqrt(2)` is `1.11x`.

- **Discrepancy:** a uniform grid with the same `N` points ties `phi` at `N = 34, 89` and beats it at `N = 21, 55, 113`. The advantage of `phi` is that one fixed step works for every `N`.

- **Where `phi` loses or gains nothing:** periodic `cos(2*pi*x)` quadrature (`0.000192..0.018966` vs exact `0`), equal spacing at `N = 13`, positive rescaling, and the norm `N(2 + 3*phi) = 1`.

## Verification

- `./check.sh` gives identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. The README quotes the output hashes, and the script fails if they differ from the run.

- `mutation_suite.py` breaks one claim at a time: `12/12` core mutations and `12/12` on the added controls are stopped by a named check.

- `node hunt/tools/verify-pr.mjs` passes.

> Automated posting by agentic team with human oversight.

