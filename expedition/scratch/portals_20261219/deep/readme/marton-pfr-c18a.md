# C_18a: Polynomial Freiman-Ruzsa (Marton's Conjecture) Covering Exponent Upper Bound

## Certified Record

- **Constant:** $C_{18}$ (`18a`, upper bound on the Polynomial Freiman-Ruzsa / Marton covering exponent over $\mathbb{F}_2^n$).
- **Certified Upper Bound:**
  $$c_{\mathrm{KL}} \le \frac{1{,}992{,}945{,}963}{500{,}000{,}000} = 3.985891926, \qquad C_{18} = 1 + c_{\mathrm{KL}} \le \frac{2{,}492{,}945{,}963}{500{,}000{,}000} = 4.985891926.$$
  The exact unrounded certificate fraction is $C_{18} = 4.985891925611\ldots < 2492945963/500000000$ (first sub-`4.986` certified upper bound).
- **Strict Improvements:**
  - **vs. live record (`[Iqb2026h]`, `4.986800651`):** `-0.000908725` (`-9.08725e-4`).
  - **vs. open PR #1062 (`4.986140568960`):** `-0.000248642960` (`-2.48643e-4`).
  - **vs. `[U2026]` (`4.998086352`):** `-0.012194426`.

## Method

1. **100% Native `[U2026]` / `[Iqb2026h]` Row Semantics:**
   All `507` identities (`112 klbranch` in `inner` mode at `kl_trial = 1993/500 = 3.986` + `395 klstep` in `kl` mode descending monotonically from elementary initialization `b_0 = 16`) use exclusively native `r5_cert.py` / `Diagram` row tags: zero `general` rows, zero uniform-only `klplus` rows, zero infinitesimal `tmix` limits, and zero common bootstrap.
2. **Finer Finite-Weight `tri_mix` (`klself_mix` + `triangle`) Expansion & Exact `QQ` Basis Extraction:**
   We preserve the `112` exact `klbranch` cyclic-envelope identities (`max ratio = 0.999996504117... < 1`) and `klstep0..94`, then expand the `kl`-mode row menu with finer explicit rational mixing weights `p` down to `1/65536` on active `klself_mix` pairs together with matching `triangle` rows, and certify `300` additional exact rational contractions (`klstep95..394`). Because `scale = max(1, kl_cap / kl_trial)` remains valid below `kl_trial = 3.986`, the universal KL descent breaks cleanly below `3.986` (`C_18 < 4.986`) down to `c_KL = 3.985891925611...` (`C_18 = 4.985891925611...`).
3. **Zero-Float Exact Rational Verification:**
   Every identity is encoded with strictly positive decimal integer multipliers and a positive integer denominator (`164,492` total multipliers across `507` identities) and checked to exact zero coordinate residual in `fractions.Fraction`.

## Files

- `verify_c18a.py`: Standalone pure-stdlib zero-float Python 3 verifier (0 floats, 0 third-party dependencies, 14/14 adversarial negative controls).
- `c18a_cert.json.gz`: Exact rational certificate (`507` identities, `164,492` strictly positive exact integer multipliers).

## Verification

```sh
python3 -W error verify_c18a.py
```

Verified output:
- Exit code `0`, zero warnings, zero floats.
- Runtime: `~14s` total (`13.6s` full certificate verification + `14/14` adversarial negative controls rejected cleanly).
