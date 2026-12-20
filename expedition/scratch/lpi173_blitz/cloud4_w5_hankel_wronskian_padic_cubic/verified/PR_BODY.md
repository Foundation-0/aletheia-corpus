## Summary

Adds `studies/four-orbit-super-vandermonde/`: a standalone Pure-`Init` Lean 4.36.0 formalization (`import Init` only, zero Mathlib) and exact-integer Python oracle establishing the four-orbit super-Vandermonde factorization, universal positive Hankel positivity, sharp quadratic jet congruences, and complete all-depth $p$-adic lifting classification (including both odd primes and the shifted quartic-rate $p = 2$ regime) for $f_q(x) = q x (1 + x)$:

$$D_q(X) = q^{10} a b c d \,\Delta(X)\, R_q(X), \qquad R_q(X) > 0, \qquad R_q(gX) \equiv 10 + 2q + (12 + 8q)g\sum_i x_i \pmod{g^2}.$$

## What is proved in Lean 4 (`FourOrbitSuperVandermonde.lean`, 29 public theorems)

- **Super-Vandermonde factorization & positive Hankel specialization (`step`, `cols`, `rows`, `factor`, `positive`, `regular`, `order_pos`, `orbit_lt`, `hankel_pos`):** Factors $D_q(a, b, c, d) = B_q(a, b, c, d) R_q(a, b, c, d)$ with an explicit positive affine-in-$q$ residual $R_q$, proving $D_q(X) \ne 0 \iff \Delta(X) \ne 0$ on $\mathbb{Z}_{>0}^4$ and proving strict positivity of every positive ordered determinant and every positive quadratic-orbit order-four Hankel determinant `hank D q x`.
- **Valuation transfer, sharp quadratic jet, and odd-prime all-depth lifting (`shift`, `valuation`, `jet`, `law`, `sharp`, `liftLaw`, `allDepths`, `prime_three`, `allDepths_three`, `sharp_three`):** Establishes exact valuation transfer $v_p(D_q) = v_p(B_q) + v_p(R_q)$, quadratic jet divisibility mod $g^2$, kernel-checked two-sided cubic boundary witnesses at $p = 5$ (`(5, 40)` and `(15, 30)`) and $p = 3$ (`(1, 12)` and `(1, 48)`), and all-depth lifting $p^{N+k} \mid D_q(pX) \iff p^k \mid (q - r_k)$ for every odd prime $p = 1 + 2m$ (explicitly instantiated at $p = 3$, $m = 1$).
- **Universal 2-divisibility and quartic-rate shifted 2-adic lifting (`prime_two`, `residual_even`, `R_even_eq_two_Rhalf`, `two_adic_slope_mod32`, `two_adic_jet_boost`, `liftLawPow`, `allDepths_two`, `allDepths_two_quartic`, `sharp_two_nodes`):** Proves $2 \mid R_q(a, b, c, d)$ unconditionally on all of $\mathbb{Z}^5$, proves the sharp mod-$32$ slope identity $S(2X) \equiv 2 \pmod{32}$ (explaining the $v_2(S) = 1$ parity wall blocking unshifted lifting at $p = 2$) and the extra 2-adic jet factor $8 \mid R_q(2X) - L_q(2X)$ (sharp at mod $16$ via `(3, 2, 2, 2, 4)` and `(3, 2, 2, 4, 4)`), and recovers exact shifted all-depth 2-adic lifting $2^{N+1+4k} \mid D_q(2X) \iff 2^{4k} \mid (q - r_k^{(2)})$ gaining four bits per iteration.

## Scope

The theorems cover order-four Casoratian and Hankel determinants of $f_q(x) = q x (1 + x)$ over $\mathbb{Z}$. Higher-order determinants ($m \ge 5$), general polynomial orbits, non-fixed Hankel $p$-adic root curves $X(q)$, and literature priority remain open.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`): exit 0, zero warnings, zero `sorry`, zero custom axioms, zero `native_decide`.
- **Kernel replay:** `leanchecker -v FourOrbitSuperVandermonde` and `leanchecker --fresh FourOrbitSuperVandermonde` both exit 0 on Lean 4.36.0.
- **Axiom audit (`CheckAxioms.lean`):** all 29 public theorems depend solely on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact-integer Python oracle (`verify_four_orbit_super_vandermonde.py`):** byte-identical PASS across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (3,000 randomized positive cases across three seeds, 144 positive Hankel determinants, 7,776 universal-evenness tuples, 200 quartic-rate 2-adic lifts, 100 $p = 3$ lifts, sharp boundary witnesses at $p = 2, 3, 5$, and 1,635 negative controls); zero AST `Assert` nodes, zero floats.
