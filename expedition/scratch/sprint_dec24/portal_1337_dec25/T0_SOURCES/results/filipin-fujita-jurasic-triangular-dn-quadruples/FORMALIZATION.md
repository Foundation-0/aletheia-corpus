# Lean formalization of the triangular $`D(n)`$-quadruple theorem

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the prime case of Conjecture 1.3 with Claude Opus 5.6 in [PR #2801](https://github.com/1337isnot1337/solved-conjectures/pull/2801). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/53bd93f7923bea33d0d2a90710ae10dee740669f) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51189258300/job/158103978780).

The target is Conjecture 1.3 of Filipin–Fujita–Jurasić ([arXiv:2611.25270](https://arxiv.org/abs/2611.25270)), proved in Theorem 1 of the [written proof](PROOF.md). The final statement is `TriangularDnQuadruples.prime_obstruction`. Its statement matches the goal file `integrations/prove2me/missions/filipin-fujita-jurasic-triangular-dn-quadruples/goal.lean` word for word, and the definition `quadruple` is copied from that mission's definition file into the namespace `TriangularDnQuadruples`.

**Lean excerpt**

```lean
theorem prime_obstruction (k p : ℕ) (hk : 0 < k) (odd : Odd k)
    (hp : p.Prime) (h : p = 4*k-1 ∨ p = 4*k+1) :
    let n := (p^2-1)/8
    ¬ ∃ s : Finset ℕ, n ∈ s ∧ 2*n ∈ s ∧ quadruple n s
```

In words: let $`k`$ be an odd positive integer and let $`p = 4k - 1`$ or $`p = 4k + 1`$ be prime. Put $`n = (p^2 - 1)/8`$, which equals $`2k^2 \mp k`$. Then no finite set $`s`$ of natural numbers contains both $`n`$ and $`2n`$ and is a triangular $`D(n)`$-quadruple. Here `quadruple n s` says that $`s`$ has exactly four elements, every element is positive, and for any two distinct elements $`a, b`$ there is an $`r`$ with $`2(ab + n) = r(r + 1)`$, that is, $`ab + n`$ is the triangular number $`r(r+1)/2`$. Nothing is assumed: `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/TriangularDnQuadruples.lean)

## Structure

The main file combines three steps.

- `pellSolution_of_quadruple` ([Reduction](../../lean/Conjectures/TriangularDnQuadruples/Reduction.lean), with [Pell](../../lean/Conjectures/TriangularDnQuadruples/Pell.lean)) is Section 3 of the written proof. It turns such a quadruple into a solution `PellSolution p n c' d' Z' l j` of the Pell system (1): $`1 \le l \lt j`$, $`8nc' + 1 = S_l^2`$, $`16nc' + 1 = T_l^2`$, $`8nd' + 1 = S_j^2`$, $`16nd' + 1 = T_j^2`$ and $`8p^2c'd' + 1 = Z'^2`$. Here $`S_r = P_{2r+1}`$ (`Sp r`) and $`T_r = Q_{2r+1}`$ (`Tp r`) come from the powers $`(3 + \sqrt 8)^r = V_r + U_r\sqrt 8`$. The proof uses the fact that $`2`$ is not a square modulo $`p`$.
- `no_small` ([Small](../../lean/Conjectures/TriangularDnQuadruples/Small.lean)) is Section 6. There is no solution with $`l \le 4`$.
- `no_large` ([Link](../../lean/Conjectures/TriangularDnQuadruples/Link.lean)) covers Sections 4, 5, 7 and 8. There is no solution with $`l \ge 5`$.

Supporting files:

- [Rickert](../../lean/Conjectures/TriangularDnQuadruples/Rickert.lean), [RickertAlg](../../lean/Conjectures/TriangularDnQuadruples/RickertAlg.lean), [PartialFraction](../../lean/Conjectures/TriangularDnQuadruples/PartialFraction.lean) and [Binom](../../lean/Conjectures/TriangularDnQuadruples/Binom.lean) prove `rickert_gap`. For every order $`k \ge 1`$, every integer $`M \ge 2`$, and all integers $`q \ne 0`$, $`p_1`$, $`p_2`$, it gives
  $`1 \le \lvert q\rvert\, R(k, M) + P(k, M)\,(\lvert q\sqrt{1 - 1/M} - p_1\rvert + \lvert q\sqrt{1 + 1/M} - p_2\rvert)`$
  with explicit `Rb` and `Pb`. The proof builds Padé polynomials from a partial fraction decomposition with poles $`0, \pm 1`$ and shows a $`3 \times 3`$ determinant is nonzero. This is the Section 5 gap principle, with the module's own explicit constants.
- [Approx](../../lean/Conjectures/TriangularDnQuadruples/Approx.lean) is Section 4. Take $`q = pT_lS_j`$, $`p_1 = 4nZ'`$, $`p_2 = pS_lT_j`$ and $`M = T_l^2`$. Then `approx_bound` gives $`\lvert q\theta_1 - p_1\rvert + \lvert q\theta_2 - p_2\rvert \le 2p^2M/q`$, and `gap_iterate` turns overlapping orders of the gap principle into an upper bound for $`q`$.
- [Large](../../lean/Conjectures/TriangularDnQuadruples/Large.lean) iterates the gap principle. `q_le_of_gap` holds for a general starting order $`k_0`$. For $`M \ge 65918161`$, `q_le_of_large` takes $`k_0 = 4`$ and gives $`q \le 157M^8`$.
- [Forms](../../lean/Conjectures/TriangularDnQuadruples/Forms.lean) is Section 7. `window_real` works with real variables. It takes the integrality properties of the five forms $`I_0, J_1, I_1, I_2, I_3`$ as hypotheses, together with $`q^2 \ge 16.98p^2M^2`$ and $`q \le 157M^8`$. It concludes that $`q`$ lies in Zone 2, $`15.5M^2T \lt q \lt 0.501p^2M^2`$, where $`T = T_l`$, so $`T^2 = M`$.
- [Size](../../lean/Conjectures/TriangularDnQuadruples/Size.lean) and [Zone](../../lean/Conjectures/TriangularDnQuadruples/Zone.lean) are Section 8. `zone_empty` shows that Zone 2 contains no solution.
- [Link](../../lean/Conjectures/TriangularDnQuadruples/Link.lean) proves the hypotheses of `window_real` for an actual solution with $`l \ge 5`$ and then applies `zone_empty`. Primality enters through `two_mul_ge_of_dvd`: $`2I_0 \equiv Z' \equiv \pm 1 \pmod p`$, so a positive $`I_0`$ has $`2I_0 \ge p - 1`$. The evenness of $`J_1`$ follows from the oddness of $`p`$, $`S_l`$, $`T_l`$, $`S_j`$ and $`T_j`$.

## Differences from the written proof

The formal proof follows the written architecture. Several steps were reworked for the formalization, and each changed step is proved in Lean.

- **Section 7.**
  - Exact closed forms replace the power series of Lemma 7.1. With $`x = 1/M`$, $`t = \theta_1 + \theta_2`$ and $`u = 2 - t`$, the identities `idJ`, `id1`, `id2` and `id3` give $`g_1 = xu/t`$, $`f_1 = xu^2/t`$, $`f_2 = -u^4(16 + 7t)/4`$ and $`f_3 = xu^5(11t + 30)/(4t)`$.
  - `u_bounds` gives $`x^2/4 \le u \le 0.2500001x^2`$.
  - The interval eliminations are carried out in terms of $`q`$, not $`d'`$. The excluded ranges and the forms that exclude them are listed below.

    | Step | Form | Excluded range of $`q`$ |
    |---|---|---|
    | 1 | $`I_0`$ | $`q \le 0.6pM^2`$ |
    | 2 | $`J_1`$ | $`0.6pM^2 \lt q \le 15.5M^2T`$ |
    | 3 | $`I_1`$ | $`0.501p^2M^2 \le q \le 31.9M^4`$ |
    | 4 | $`I_2`$ | $`31.9M^4 \le q \le 33M^6`$ |
    | 5 | $`I_3`$ | $`33M^6 \le q \le 157M^8`$ |

  - The upper end $`157M^8`$ comes from the module's own Rickert constants with $`k_0 = 4`$.
- **Section 8.**
  - The window inequalities used are $`nb \gt 27000a^4`$ and $`b \lt 291na^3`$, with $`a = U_lU_{l+1}`$ and $`b = U_jU_{j+1}`$. They follow from Zone 2.
  - From these, `zone_empty` derives $`3l + 3 \le j \le 4l - 1`$ and the two lower bounds on the gcd sum. Under these four inequalities `gsum_cases` leaves only $`(l, j) = (6, 21)`$.
  - That pair is excluded because $`n`$ is odd and divides $`\gcd(a, b) = 8482110`$, so $`n \le 4241055`$. This contradicts $`nb \gt 27000a^4`$, which at $`(6, 21)`$ forces $`n \gt 6395524`$.
- **Section 6.**
  - The divisibility $`n \mid A_l/8`$ and the condition $`p \equiv 3, 5 \pmod 8`$ leave fourteen pairs $`(l, p)`$ with $`p`$ prime. One composite value in these residue classes, $`p = 69`$ with $`l = 3`$, also satisfies the divisibility and is discarded by primality.
  - The gap principle with the module's constants uses $`k_0 = 26, 7, 5, 4`$ for $`l = 1, 2, 3, 4`$. It bounds $`j \le 105, 46, 45, 45`$, which is weaker than the written table but still finite.
  - Each remaining $`j`$ is then excluded by one of two checks. Either $`2n \nmid U_jU_{j+1}`$, or $`8p^2c'd' + 1`$ is a non-square modulo one of two or three listed moduli (`rangeOK`, `rangeOK_spec`).
  - The written proof instead tests candidate pairs for exact squareness. Our check replaces that test, so the Lean proof does not use `verify.py`.

## Computation

- The finite checks of Section 6 run in the kernel through `decide +kernel`. These are the enumeration of $`p \lt 986`$, the values of `Sp` and `Tp`, and the fourteen `rangeOK` instances. Together they take under half a minute.
- `norm_num` evaluates the numerical inequalities for `Pb` and `Rb` at the four values of $`M`$.
- `Uy 5 * Uy 6 = 8239770` and the values of $`a`$ and $`b`$ at $`(6, 21)`$ are checked by `decide`.
- There is no `native_decide`, no `sorry` and no custom axiom.
- `lake build Conjectures.TriangularDnQuadruples` builds the whole module in about five minutes on one core.

## Coverage

The module proves Theorem 1 of the written proof, which is Conjecture 1.3, completely, and with the stated quantifiers. Its Lean statement is the goal statement exactly. The composite-parameter supplement in [INERT.md](INERT.md) is not formalized: that every prime factor of $`p`$ being $`3`$ or $`5`$ modulo $`8`$ already excludes the quadruple, and that no extension has both further elements divisible by $`p^2`$.
