# Generic many-term abc, mixed Fermat–Catalan, and polynomial/Möbius expansion

Nine Lean 4 modules (72 public theorems, 2,379 lines) that fire directly on the internal rank-1-pole logarithmic-Jacobian engine `New.Vojta.Inequality.LogJacobianBound` from [lsernau/abc-lean](https://github.com/lsernau/abc-lean) (Apache-2.0), bypassing the black-box `abc` wrapper endpoints. Two post-`abc` frontiers fall out of the same engine.

## What this adds

**Uniform additive–multiplicative expansion** (namespace `SumProduct`). The upstream fixed-translation sum-product theorem is upgraded to an arbitrary-slope affine gauge `ρ : F → Fˣ` with zero dependence of the tower threshold on `ρ`. From this one engine: shifted products `c·|A|^(2-ε) ≤ max(|A·A|, |(A+t)·(A+t)|)` uniform over all nonzero shifts and bounded-degree fields; iterated shifted products `c·|A|^(h-ε) ≤ max(|A^h|, |(A+t)^h|)` for all `h ≥ 2` with large-set exponent `h - (h-1)²/(n+1)` via quantifier swap; coefficient-uniform polynomial expansion `c·|A|^(2-ε) ≤ max(|A·A|, |{g(y)a + h(y)}|)` for all `g ≠ 0`, `deg h ≥ 1`; and all four single-zero non-monomial `PGL₂(F)` Möbius families.

**Generic many-term abc and mixed Fermat–Catalan** (namespace `GenericAbc`). For `m ≥ 2`, `B ≥ 2`, `m ≤ 2^(B-1)`, `E ≥ inequalityConstant(m-1+[K:ℚ], B)`, nonzero `x` with `∑x_i = 0` and `¬HasRelationOfSize E (independentRatios x)`:

```
(1 - 1/B) · (logHeight x / [K:ℚ]) ≤ truncatedCount + log m + log(rootDiscr K) + E/B
```

with simultaneous `1+ε` slopes on both radical and discriminant. This strictly beats `AbcManyTerms` (`C(m,2)+ε`) and Browkin–Brzeziński (`2m-3+ε`) outside the explicit bounded-size polynomial relation locus. The mixed-exponent Fermat–Catalan variant covers `σ = Σ 1/p_i < 1` under sharp local primitivity, with explicit diagonal surfaces N=5 (margin 1/30), N=6 (1/12), N=8 (1/6) — three degrees omitted by the upstream `FourTerm` theorem — and primitive `x⁴+y⁵+z⁶=w⁷` (margin 17/420).

## Negative controls: the hypotheses are sharp

Four kernel-verified theorems certify these are genuine mathematical boundaries, not proof artefacts:

- **Browkin–Brzeziński** (`browkin_brzezinski_*`): `x(k) = ((2^k-1)², -2^(2k), 2^(k+1), -1)` satisfies `HasRelationOfSize 4` (norm 13) and `HasRelationOfSize 3` in the `x₃`-chart (norm 5), with `h(x) ≥ 2 log rad(x) - 2 log 2`. Relation exclusion is necessary for exponent `< 2`. Unrestricted Browkin–Brzeziński remains open.
- **Constant-intercept** (`constant_intercept_gp_obstruction`): `A_M = {2^i}` has `|A_M·A_M|, |{ya+c}| ≤ 2M-1`, proving `deg h ≥ 1` is sharp.
- **Non-primitive mixed powers** (`crt_nonprimitive_4567_exists`, `crt_ratio_grid_dense`): `λ = s^210·t^84·(s²+t+1)^300` solves `x⁴+y⁵+z⁶-w⁷=0` on the Zariski-dense ratio grid. Primitivity is essential for unequal exponents; the non-primitive case remains open.
- **Möbius Case 4** (`mobius_case4_two_point_intersection`, `mobius_three_point_cancellation`): curves `(1,1)` and `(2,9/10)` intersect at both `(3/2,1)` and `(6/5,4)`, blocking affine straightening. Three-point cancellation eliminates the ghost root, but exact discrepancy `Δ_N = 5(3N-10)/((N+5)(3N+10)) → 0` with `|c-c'| = 1` leaves full Case 4 `PGL₂(F)` open pending anchor separation.

## Verification

| Gate | Result |
|---|---|
| Lean `v4.36.0` (`-DwarningAsError=true`) | 9/9 modules compile, 0 warnings |
| `leanchecker -v` independent kernel replay | 9/9 PASS |
| `#print axioms` audit | 72/72 theorems, axioms `⊆ [propext, Classical.choice, Quot.sound]` |
| Forbidden token scan (incl. comments) | 0 matches |
| Exact-rational Python oracle (3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`) | 3/3 PASS, byte-identical output, 0 floats, 0 bare asserts |

The oracle cross-checks every finite computation independently of Lean: set-product powers against multiset enumeration, Möbius normal forms, 112 signed hyperplane minors, Browkin–Brzeziński relations for `k = 1..20`, the CRT non-primitive grid, and the exact Möbius Case 4 discrepancy formula.

## License

Apache-2.0. See `LICENSE` and `NOTICE` in the study directory. Upstream `New.Vojta.Inequality.LogJacobianBound` and `New.Corollaries` infrastructure credited to [lsernau/abc-lean](https://github.com/lsernau/abc-lean) under Apache-2.0.
