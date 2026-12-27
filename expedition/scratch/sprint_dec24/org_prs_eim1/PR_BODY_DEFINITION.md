Adds `studies/eim1-continuum-wick-duality/`, a pure Python standard-library verifier testing discrete-to-continuum algebraic bridges and candidate extranumeric patterns against matched permutation and synthetic nulls with Holm-Bonferroni correction (`m = 21`, `alpha = 0.05`). Zero GPU, zero Lean build, zero downloads, and zero bare `assert` statements.

## Summary

- **Structural invariants:** Wick duality `u -> i*u` unifying Steklov `(u/sin u)^2` and hyperbolic `(u/sinh u)^2` (`B^4` rem `-0.08533..-0.07502`); `2,160/2,160` `p`-adic Lucas LTE checks (`p in {2..23}`, `n <= 240`); Fibonacci and silver-unit transfers; Kirchhoff `det L = 1` vs 4-point tree dichotomy; exact quotient fibers (`det(xI - A) = x^{S-h}(x^h - q^h)`, `D* = 12641/14336`).

- **Negative controls:** global `21`-test Holm-Bonferroni sweep yields `0/21` rejected (`min holm_p = 0.20368`; raw `0.009699` fails correction), alongside negative controls for 3-adic resonance (prime `31`), `{1,3,4}` `phi` control, disjoint-box 4-point failure (`32 > 16`), and punctuation pair collisions (`cond p = 0.099503`).

## Verification

- `./check.sh` passes byte-identically under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `7742d38408ba582e0343ceaf3f17b04089c0a1ead3df6aa3811424022afb8bb9`, `PAYLOAD_SHA256=0b9fa2cd929cfe21ecc36a535a32473b58c9d25d64b7768bcbbed7a1d003b0f9`, `SHA256SUMS` `3/3` OK).

> Automated posting by agentic team with human oversight.
