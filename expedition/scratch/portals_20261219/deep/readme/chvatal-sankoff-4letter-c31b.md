# Certified Upper Bound `C_31b < 0.677448147176044` (Four-Letter Chvatal-Sankoff Constant)

Exact zero-float rational certificate establishing:
$$C_{31b} = \gamma_4 \le \frac{2\log(4z) + 3 \cdot 4^{-15}\Delta}{\log\lambda} < \frac{677448147176044}{10^{15}} = 0.677448147176044^*.$$

## Summary

- **Previous best upper bound (`[Son2026h]`):** `0.677448147183*` (exact `2*log(4z)/log(lambda)` in `[0.6774481471822523, 0.6774481471822524]` on `S**^{red}_{7,7}` at `z = 161/1000`, `lambda = 2727609887/10^10`).
- **New certified upper bound:** `0.677448147176044*` (exact interval `[0.6774481471760437, 0.6774481471760438]`).
- **Strict improvement:** `>= 6.2086 * 10^-12` over `[Son2026h]`'s exact direct bound (`>= 6.956 * 10^-12` over `0.677448147183`).
- **Method:** Adapts `[Gu2026]`'s run-shortening KL-divergence redistribution framework to the four-letter alphabet `Sigma = {0, 1, 2, 3}` and the prefix-padded single-step mask-closed automaton `S**_{7,7}` of `[Kir2026]` / `[Son2026h]`, using zero-gap-modification match shortening (`b = 2h - 1 = 13`, `a = 3`, `k = 15`) and quantile-matching redistribution. See [`PROOF.md`](PROOF.md).

## Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (no external dependencies, `< 1s`, `< 25 MB` RSS):

```bash
python3 verify_c31b.py
```

The verifier checks:
1. Self-AST audit (`0` float literals, `0` `assert` statements, `0` `math`/`random` imports).
2. Calibration against `[Son2026h]`'s direct bound `2*log(4z)/log(lambda)`.
3. Exact rational verification of `0 < z < r < 1/4`, `g_0 < 1 < g_1`, slice-mass identities, direct `Z(0) < 0` tail bound, `atanh` logarithm enclosures, and geometric-series tail for `Delta`.
4. Deterministic zero-float Covering Lemma audit on `S**_{3,3}` and `S**_{7,7}` (`120` trials, `0` rejections, including `140` forced `k_div = 1` zero-gap hits).
5. `7/7` planted-error negative controls strictly rejected.

## Upstream Attribution

Builds directly on `[Son2026h]` (`S**^{red}_{7,7}` exact integer certificate), `[Kir2026]` (`S**_{hx,hy}` single-step mask-closed automaton), `[Gu2026]` (run-shortening KL redistribution method), `[L2009]` (Lueker's transfer-matrix framework), and `[CS1975]`. Prepared with AI assistance under human direction and review.
