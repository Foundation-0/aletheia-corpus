## Summary

Formalizes in Pure-`Init` Lean 4.36.0 (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) the exact $p$-adic valuation splitting, Cassels–Tate layer readout, Kodaira–Tamagawa & Mazur torsion bounds, isogeny/twist jump identities, rank-2 height determinants, and the Weil–étale archimedean barrier behind the strong BSD quotient for elliptic curves of rank $r \ge 2$.

### Modules & Key Theorems (`studies/bsd-padic-valuation-weil-etale-bridge/pkg/`)

1. **`PadicValuation.lean`:** Kernel-decidable $p$-adic valuation on `Nat` (spec, maximality, multiplicativity), exact quotient splitting $q = x + c - 2t$, parity law $q \equiv c \pmod 2$, Selmer–Sha–torsion rank identity, and decided $v_2$ exponents (`0, 0, 0, -1, 0`) on the five benchmark models (`389a1`, `433a1`, `2454A`, `2454B`, `5077a1`).
2. **`CasselsTate.lean`:** Paired elementary divisors $\bigoplus_i (\mathbb{Z}/p^{e_i})^2$: square order, even $p$-rank, layer readout $b_n = 2\sum \min(e_i, n)$, even nonincreasing step widths, plateau criterion, level-count identity, and sharp two-sided interval $b_n \le x_p \le b_n + (N - n) d_n$.
3. **`KodairaTamagawa.lean`:** Exact Tamagawa options across all Kodaira fiber types, additive envelopes $c \mid 12$ ($v_2 \le 2, v_3 \le 1$), non-split multiplicative $c = \gcd(n, 2) \mid 2$, decided component-action counts, and compact valuation bounds.
4. **`MazurTorsion.lean`:** All 15 Mazur torsion groups, orders dividing $5040$, denominator costs bounded by $(8, 4, 2, 2)$ at $p = 2, 3, 5, 7$, and denominator dividing $5040^2$.
5. **`WeilEtale.lean`:** Prime-power injectivity, the **archimedean barrier** (distinct good primes cannot share a rational log ratio, ruling out finite-Frobenius methods over $\mathbb{Q}$), slope balance $q^\chi q^d q^h = q^b$, and characteristic-prime correction $v_{p_0}((2q-1)/q) = -f$.
6. **`IsogenyTwist.lean`:** Isogeny jump identity $v_p(Q'/Q) = 2j - rD - w$, parity law $w + \Delta C_p + rD \equiv 0 \pmod 2$, index interval, kernel-formula consistency, prime-to-degree vanishing, quadratic-twist splitting, and the exact conductor-`2454` jump ($v_2(Q'/Q) = -1$ with equal Sha exponents).
7. **`HeightDeterminants.lean`:** Rank-2 four-height identity $4\det = q(e_1 + e_2)q(e_1 - e_2) - (q(e_1) - q(e_2))^2$, Sylvester positivity ($\mathrm{Reg}_\infty > 0$) contrasted with decided $\mathbb{Q}_p$-valued Gram determinant vanishing/negativity witnesses, supersingular Euler-factor valuation $-2$, and discreteness-of-squares comparison.

### Verification

- **Lean 4.36.0 (`lake clean && lake build --wfail`):** `RC=0` (16/16 jobs), 7 Pure-`Init` root modules, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms.
- **Independent Kernel Replay:** `lake env leanchecker -v` (`RC=0`, 7/7 modules) and `lake env leanchecker --fresh` (`RC=0`, 7/7 modules).
- **Exact $\mathbb{Z}/\mathbb{Q}$ Verifier (`verify_bsd_valuation_bridge.py`):** `12,463/12,463` checks PASS across all 7 sections (zero floats, zero bare `assert`s, self-auditing source hygiene); byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (SHA-256 `f3b226c6de229b35c26c2c34ce104e605b95cfb5d52546df0f411867bcb618c1`).
