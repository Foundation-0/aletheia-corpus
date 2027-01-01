# Swarm AO Brief — `mb-lean-certifier` (`LPI-495 U-2`: Pure-`Init` Lean 4.37.1 Formalization `MockingbirdCert.lean`)

## Mission
Formalize the exact algebraic & rational-interval core of `GrigoryEvko/mockingbird` (`LPI-495 U-2`) in a standalone, zero-`sorry`, zero-axiom, zero-`native_decide`, pure-`Init` Lean 4.37.1 file `lean_mb/MockingbirdCert.lean`!

## Hard Safety & Verification Gates
- **PERMANENT BAN:** NEVER run `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug).
- Wrap EVERY `lean` and `leanchecker` command in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --timeout-seconds 300 --exec ...`
- Use ONLY `import Init` (zero `Mathlib` wait), zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings (`lean -DwarningAsError=true`), and verify `leanchecker --fresh` exits `0`!

## Concrete Theorems to Formalize (`lean_mb/MockingbirdCert.lean`)
Use an exact `Q` (`Int × Nat` or scaled exact `Int` rational representation — binder-quantified `∀`, zero toy concrete-only stubs!):
1. **Exact `int64` Ceiling Squared-Norm Order-Independence:** Commutativity & associativity of exact integer chunk accumulation (`∀` list permutations / binary reduction trees give IDENTICAL integer sum!) + exact upper/lower sandwich bound $\sum x_i^2 \le 2^{-(B-2e)} \sum \lceil x_i^2 2^{B-2e} \rceil < \sum x_i^2 + N \cdot 2^{-(B-2e)}$ + overflow safety theorem for `int64`!
2. **Exact 2-Slice FP8 E4M3 Residual Split Error Bound:** Formalize exact dyadic quantization $q_1(x)$ (3-bit mantissa -> step $2^{-4}$ on $[1/2, 1]$ -> max error $2^{-5}$) and 2-slice residual $q_2(x) = q_1(x) + 2^{-6} q_1(2^6(x - q_1(x)))$, proving unconditionally over exact rationals that $|x - q_2(x)| \le 2^{-10} < 2^{-9}$ (strictly beating BF16's 7-bit mantissa rounding floor $2^{-8}/2 = 2^{-9}$!)!
3. **Exact Quintic $A_2$ Triple-Critical Fixed Point & Monotone Contraction Envelope:** For the classical quintic polar polynomial $f(s) = \frac{15}{8} s - \frac{10}{8} s^3 + \frac{3}{8} s^5$:
   - Prove $f(1) = 1$, $1 - f(s) = \frac{1}{8}(1-s)^3(8 + 9s + 3s^2)$ (exact algebraic triple-root factorization at $s=1$, proving $A_2$ triple-criticality $f'(1)=f''(1)=0$ AND strict positivity $0 < f(s) \le 1$ on $(0,1]$ AND cubic convergence $|1 - f(s)| \le \frac{5}{2}|1-s|^3$ on $[0,1]$!),
   - Prove the exact perturbation stability envelope under additive per-step rounding error $|\delta| \le \varepsilon$ (and exact interval enclosure theorems for the rational `CERT6/7/8` schedules from `@mb-rational-cert`!).
4. Verify `lean -DwarningAsError=true` AND `leanchecker --fresh` (via `host_resource_guard.py --pool lean`) BEFORE posting `[done]`!
