# Certified Upper Bound `C_31b < 0.677442958690899` (Four-Letter Chvatal-Sankoff Constant)

Exact zero-float rational certificate establishing:
$$C_{31b} = \gamma_4 \le \frac{2\log(4z) + 3 \cdot 4^{-15}\Delta}{\log\lambda} < \frac{677442958690899}{10^{15}} = 0.677442958690899^*.$$

## Summary

- **Previous best upper bound (`[NW2026-31b]`):** `0.677442958697*` (exact `2*log(4z)/log(lambda)` in `[0.6774429586969989, 0.6774429586969990]` on `[Son2026h]`'s `S**^{red}_{7,7}` automaton at `z = 1617/10000`, `lambda = 2762742772/10^10`).
- **New certified upper bound:** `0.677442958690899*` (exact rational enclosure `[0.6774429586908986, 0.6774429586908987]`).
- **Strict improvement:** `>= 6.1003 * 10^-12` over `[NW2026-31b]`'s exact direct bound (`>= 6.101 * 10^-12` over the displayed `0.677442958697`).
- **Method:** Applies the four-letter zero-gap-modification run-shortening KL-divergence redistribution framework (`[Gu2026]`, `[Tir2026-31b]`) with `b = 2h - 1 = 13`, `a = 3`, `k = 15` directly to `[NW2026-31b]`'s certified positive integer witness on `[Son2026h]`'s `S**^{red}_{7,7}` automaton (`N = 626,120,518` orbits). See [`PROOF.md`](PROOF.md).

## Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (no external dependencies, zero warnings, `~1.2s` runtime):

```bash
python3 -W error verify_c31b_v2.py
```

The verifier checks:
1. Self-AST audit (`0` float literals, `0` `assert` statements, `0` `math`/`random`/`decimal`/`numpy` imports).
2. Calibrations against `[Son2026h]` (`2*log(4*161/1000)/log(2727609887/10^10) < 0.677448147183`) and `[NW2026-31b]` (`2*log(4*1617/10000)/log(2762742772/10^10) < 0.677442958697`).
3. Exact rational verification of `0 < z < r < 1/4`, `g_0 < 1 < g_1`, slice-mass identities (`t = 0..15`), direct `Z(0) < 0` tail bound, `atanh` logarithm enclosures, and geometric-series tail for `Delta`.
4. Deterministic zero-float Covering Lemma audit on `S**_{3,3}` and `S**_{7,7}` (`120` trials, `0` rejections, `op1=200`, `op2=389`, including `140` forced `k_div = 1` zero-gap hits).
5. `7/7` planted-error negative controls strictly rejected.

## Upstream Attribution

Builds directly on `[NW2026-31b]` (Devin Wright / NIGHTFALL, `S**^{red}_{7,7}` positive integer witness at `z = 1617/10000`, `lambda = 2762742772/10^10`, commit `80b7e53512d28f46d536c2565ca1b516752b4fa1`), `[Son2026h]` (`S**^{red}_{7,7}` bisimulation reduction), `[Kir2026]` (`S**_{hx,hy}` single-step mask-closed automaton), `[Gu2026]` (run-shortening KL redistribution), `[Tir2026-31b]` (four-letter $S^{**}_{7,7}$ covering lemma and zero-float verifier), `[L2009]`, and `[CS1975]`.
