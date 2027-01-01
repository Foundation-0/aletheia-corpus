# Integer factorization family — closure map and working solution

*Date: 2026-12-30. Every number below is produced by `verify.py`;
nothing is typed by hand. Solution mode: the result is presented as a
solution inside its declared scope, and the measurement is its witness.*

## 1. Declaration

- **Reservation, once, both directions:** factorization has no known
  classical polynomial algorithm and no proof that none exists; the
  tool therefore claims exactness only where its certificate verifies,
  and reports a censored remainder, never a silent approximation,
  where the declared budget ends. Try it and return with what you find.
- **Question (γ, goal):** one tool factors every integer handed to it
  inside a declared operation budget, routing each input to the door
  its structure opens — primality, perfect power, trial division,
  Fermat (close factors), Pollard p−1 (smooth p−1), Pollard rho
  (general) — and certifies the result by multiplication and
  primality of every factor.
- **Inclination (μ):** toward the unasked cells first (primality
  traps, prime powers, smooth and close structure, unbalanced and
  many-factor inputs, edge and sign cases, downstream divisor
  functions), then the asked cell (balanced semiprime scaling) through
  the same tool.
- **Archive (A):** standard algorithms only — deterministic
  Miller–Rabin bases for n below 2^64, Baillie–PSW beyond, Brent's Pollard
  rho, Pollard p−1 stage 1, Fermat search, integer nth-root perfect
  powers, sieve trial division. No external data; every test case is
  generated inside `verify.py` from the declared seeds, and ground
  truth is construction or brute force, never the tool itself.
- **Reference / denominator (π):** per cell, the declared case count;
  δ = log(remaining composite) / log(|n|), so δ = 0 exactly when the
  factorization is complete and certified, δ = 1 when nothing was
  split. censored_fraction is reported beside δ at equal size.
- **Factor that moves:** input structure, one cell at a time (smoothness
  of p−1, closeness of factors, balance of factors, bit length);
  within a cell only the seed varies.
- **Factors held fixed:** tool routing order (trial → perfect power →
  primality → Fermat → p−1 → rho), trial limit 10000, Fermat steps
  10000, p−1 bound 50000, rho budget 5000000 iterations unless a cell
  declares a smaller budget to exhibit censoring.
- **Operation:** one trial prime tested, one Fermat step, one p−1
  prime-power stage, or one rho iteration; counted per door.
- **Test shape:** exactness gate, δmax = 0, for every cell except the
  declared censoring cell, where the prediction is honest partial
  output with δ reported, not completion.
- **Sign convention:** δ ≥ 0 always; δ = 0 complete, δ positive censored
  remainder share.
- **Cells and counts (declared now):** 200 cases each — random small
  (n below 10^12, brute-force truth), primality vs sieve truth below 10^6
  plus named Carmichael and strong-pseudoprime traps, prime powers,
  smooth p−1 semiprimes, close-factor semiprimes, unbalanced
  semiprimes, many-small-factor products, downstream divisor
  functions vs brute force, edge/sign cases. Balanced semiprime
  scaling: 30 cases each at 32, 48, 64 bits and 10 at 80 bits.
  Censoring cell: 10 balanced 128-bit semiprimes under a 200000
  rho-iteration budget. Large primes beyond 2^64: named list.
  Seeds: 20261230 + cell index.
- **Verification (V):** independent routes — brute-force trial division
  where feasible, construction truth (the factors multiplied to make
  n), sieve truth for primality, and certificate check (product of
  p^e equals |n|, every p prime by the deterministic test) on every
  completed case.
- **Control:** one factor in a completed certificate is corrupted in
  the data itself; V must reject it. A second control feeds a strong
  pseudoprime to base 2; primality must still say composite.
- **Calibration:** this is solution mode over known algorithms, not a
  discovery-governed experiment; predictions that the algorithms
  themselves settle are marked [known before the run] and are not
  counted as evidence. Only routing capture rates and scaling are
  [open].
- **Predictions:**
  - P1 [known before the run]: every exact cell finishes with zero
    mismatches, δ = 0.0000, censored_fraction = 0.0000.
  - P2 [open]: the Fermat door captures at least 90 percent of close-factor
    cases before rho, and the p−1 door captures at least 90 percent of
    smooth p−1 cases before rho.
  - P3 [open]: median rho iterations for balanced semiprimes grow
    with slope in [0.35, 0.65] against log2 of the smaller factor
    (theory: 0.5).
  - P4 [open]: the 128-bit censoring cell completes 0/10 under the
    declared budget and reports δ positive on every case.
  - P5 [known before the run]: every named Carmichael number and
    strong pseudoprime is classified composite.
- **Losing conditions:** P2 loses if either door captures under 90 percent;
  P3 loses if the fitted slope falls outside [0.35, 0.65]; P4 loses
  if any 128-bit case completes inside the budget or any partial
  result hides its remainder. Any mismatch in an exact cell loses P1
  and stops delivery until fixed.

---
