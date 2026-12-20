# Certified Upper Bound `C_31a < 0.8219629193816782` (Binary Chvatal-Sankoff Constant)

Exact zero-float rational certificate establishing:
$$C_{31a} = \gamma_2 \le \frac{2\log(2z) + 2^{-26}\Delta}{\log\lambda} < \frac{8219629193816782}{10^{16}} = 0.8219629193816782^*.$$

## Summary

- **Previous live record (`[TirC31a2026]`):** `0.8219629193816920*` (`j_max = 10` unperturbed run-shortening on `[Tom2026]`'s `h = 13` automaton certificate at `z = 223/625`, `lambda = 8116075413730513074 / 2^64`).
- **Competed PR target (`PR #1080`):** `0.8219629193816783`.
- **New certified upper bound:** `0.8219629193816782*` (exact rational enclosure `<= 0.8219629193816781509`).
- **Strict improvement:** `>= 1.3849 * 10^-14` over `[TirC31a2026]` (`0.8219629193816920`), and `>= 1.490 * 10^-16` over `0.8219629193816783`.

## Method

Builds directly on `[Tom2026]`'s certified `h = 13` automaton (`z = 223/625`, `lambda = 8116075413730513074 / 2^64`) and `[Gu2026]`'s run-shortening KL-divergence redistribution theorem (`b = 25`, `k = 26`, full columns `d = -1 .. -10`), adding two exact refinements:

1. **Fractional single-point column splitting on `d = -11` (`p' = 14 >= h = 13`):**
   Each run with `p = 14` is split into two disjoint fractional shares:
   - Share `beta = 22/25`: the single point `(d = -11, s = 12)` (`t = 0`) enters the max-flow domain `D`, while its tail `(d = -11, s >= 13)` (`t >= 1`) is handled separately by Operation 1 alone (valid because `Z(1) < 0` and `f_1, f_2 < 0 < f_3, ...`).
   - Share `1 - beta = 3/25`: the entire column `(d = -11, s >= 12)` (`t >= 0`) is handled separately by Operation 1 alone (valid because `Z(0) < 0`).
   Every output path at `p' = 14` receives total redistributed weight at most `beta * w + (1 - beta) * w = w`.

2. **Dual-optimal Lagrange-perturbed multiplier sequence:**
   Instead of the unperturbed `g_t = P_t / Q_t` (which violates the `m = 10` max-flow inequality when `d = -11` enters `D`), we set
   $$g_t = \frac{2^{-(t+1)}}{\lambda_0 Q_t - \nu a_{10, t}}$$
   with exact rational parameters `lam0 = 10019536490 / 10^10` and `nu = 4614615 / 10^12`, where `a_{10, t}` is the exact linear coefficient of `g_t` in the active `m = 10` max-flow constraint `B(10) - C(10) >= 0`. For all `t >= 10`, the denominator collapses to the exact closed form `C_r * r^t * (1 + |theta_tilde| * q^t)` with `C_r > 0` and `-1 < theta_tilde < 0`, yielding:
   - Exact prefix-extension bound `g_t / g_{t-1} < 1/(2z)` for all `t >= 1` (Section 5 of `[Gu2026]`).
   - Single sign change `f_0, f_1, f_2 < 0 < f_t` for all `t >= 3`.
   - Total mass inequality `sum_{t>=0} Q_t g_t < 1` with rigorous geometric tail.
   - Strict lower-set max-flow inequalities `B(m) - C(m) > 0` across all `m = 0..12` (and trivially `> 0` for `m >= 13`).
   - Rigorous lower bound `Delta >= 0.001166879120279` via `atanh` enclosures on `t = 0..9` plus exact alternating-series tail for `t >= 10`.

## Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (zero external dependencies, zero warnings, `< 0.5s` runtime):

```bash
python3 -W error verify_c31a_v2.py
```

## Upstream Attribution

Builds directly on `[Tom2026]` (`h = 13` Lueker automaton certificate), `[Gu2026]` (run-shortening KL-divergence redistribution), `[TirC31a2026]` (`j_max = 10` extension), `[L2009]`, and `[CS1975]`.
