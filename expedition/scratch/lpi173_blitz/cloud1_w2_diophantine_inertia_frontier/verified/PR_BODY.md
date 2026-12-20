## Summary

Adds `studies/quadratic-orbit-hankel-valuations/`: a self-contained Pure-`Init` Lean 4.36.0 formalisation (`import Init` only, zero Mathlib) and exact integer Python oracle proving the exact residual factorisation, universal non-singularity, and weighted-index $p$-adic valuation law for every $3 \times 3$ Hankel minor of the quadratic integer orbit $u_0 = v$, $u_{n+1} = q u_n (1 + u_n)$:

$$D = \det(u_{\alpha+\beta})_{\alpha \in (i,j,k),\,\beta \in (r,s,t)} = q^{3i + 2j + k + 3r + 2s + t} v^6 (d m - 2) \qquad \bigl(d \mid \gcd(q, v)\bigr).$$

## What is proved in Lean 4 (`QuadraticOrbitHankel.lean`, 19 public theorems)

- **Symbolic divided-difference factorisation (`diff`, `block`, `rows`, `extractQ`, `factor`):** Factors the $3 \times 3$ composition determinant for arbitrary positive step-length lists over $\mathbb{Z}$, isolating the universal Vandermonde factor $(y - x)(z - x)(z - y)$ and the residual $2 + x + y + z + q w(z)$.
- **Exact orbit-minor factorisation (`walk`, `prodQ`, `R.mul`, `term`, `gap`, `hankel`):** Propagates unit congruences $u_n \equiv q^n v \pmod{d q^n v}$ and gap congruences $u_j - u_i \equiv -q^i v \pmod{d q^i v}$ to establish $D = q^E v^6 (d m - 2)$ for all $i < j < k$, $r < s < t$, and every common divisor $d \mid \gcd(q, v)$.
- **Non-singularity, exact $p$-adic valuations, sharpness, and Chebyshev specialisation (`hankel_ne_zero`, `isPrimeInt_two`, `exactPow_mul`, `exactPow_pow`, `hankel_odd_prime_val`, `hankel_dyadic_val`, `dyadic_sharpness_witness`, `chebyshev_orbit`):** Proves $D \ne 0$ whenever $|d| > 2$, exact valuation $\nu_p(D) = E \nu_p(q) + 6 \nu_p(v) + \nu_p(2)$ for every odd prime $p \mid \gcd(q, v)$ and for $p = 2$ when $4 \mid \gcd(q, v)$, the sharp $(6, 2)$ dyadic witness $\nu_2(D) = 19$ vs $15$, and the $q = 4$ Chebyshev conjugation $1 + 2 u_n = T_{2^n}(1 + 2v)$.

## Scope

The formalised results cover all $3 \times 3$ Hankel minors of $u_{n+1} = q u_n (1 + u_n)$. Higher-order minors ($n \ge 4$) and general polynomial recurrences remain open; publication priority has not been independently verified.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`): exit 0, zero warnings, zero forbidden keywords.
- **Kernel replay:** `leanchecker -v QuadraticOrbitHankel` and `leanchecker --fresh QuadraticOrbitHankel` both exit 0 on Lean 4.36.0.
- **Axiom audit (`CheckAxioms.lean`):** all 19 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact integer Python oracle (`verify_hankel_padic.py`):** byte-identical PASS (`4800 4400 12`: 4,800 congruences, 4,400 prime-power valuations, 12/12 weight mutations rejected) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; 0 AST `Assert` nodes, 0 floats.
