# Task: Drop-In Exact-Arithmetic Quantized Training, Muon Newton-Schulz Escape & AdamW Denominator Guards (`Moissanite-Labs/siliquant`)

You are implementing a clean, standalone, zero-heavy-dependency production Python module + test suite in **`Moissanite-Labs/siliquant`**.

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PRs `#196`, `#197`, `#198`, and `#199`:**
   - First inspect `gh pr view 196/197/198/199 --repo Moissanite-Labs/siliquant --json files`.
   - Do **NOT** touch ANY file modified in `#196..#199` (`Makefile`, `siliquant/exact_guards.py`, `siliquant/kv_serving_guards.py`, `siliquant/asym_kv_allocator.py`, `siliquant/moe_router_guards.py`, or their tests)!
   - Create strictly disjoint new files:
     - `siliquant/training_ns_guards.py`
     - `tests/test_training_ns_guards.py`
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Standard library (`fractions`, `math`, `dataclasses`, `typing`) only for `siliquant/training_ns_guards.py`. Zero bare `assert` statements anywhere in `siliquant/training_ns_guards.py` or `tests/test_training_ns_guards.py` (use explicit `if not ...: raise AssertionError(...)` or `unittest` so `-O` parity is 100%).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant-training-ns-guards`, create branch `feat/training-ns-guards` from `main`, push and open PR, wait up to 90s for CI, then `rm -rf $HOME/.cache/aletheia-work/siliquant-training-ns-guards` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml15_quant_training_ns_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_moe_router_guards_receipt.txt`

## Exact Module API Specification (`siliquant/training_ns_guards.py`)
Implement clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float-safe wrappers packaging our certified quantized-training laws:

1. **RTN Dead-Zone vs Stochastic-Rounding (SR) Variance-Floor Oracle:**
   - `rtn_vs_sr_bounds(h: Fraction, delta: Fraction) -> RTNSRBoundsResult`: Exact RTN dead-zone bias ceiling $\Delta/(2h)$, exact SR stationary MSE ceiling $\Delta^2 / [4h(2-h)]$, exact worst-case crossover ratio $h/(2-h)$ crossing at $h=1$, AND exact 1D Markov/exact-state witness evaluator reproducing $\Delta=1, w^*=1/4, w_0=1$ (`h=1/4`: RTN `9/16` vs SR `3/16`; `h=3/2`: RTN `1/16` vs SR `29/112`; switch at `h=2/3`, plus `w_0=0` counterexample where RTN beats SR even at `h=1/4`).

2. **Newton–Schulz (`Muon`) Escape-Root & Repeated-Cap Guard:**
   - `newton_schulz_escape_cert(variant: str) -> NSEscapeCert`: Exact rational-squared escape root certificates for:
     - `cubic`: $f_3(\sigma) = \frac{3}{2}\sigma - \frac{1}{2}\sigma^3$, zero $\sigma_0^2 = 3$, escape $\sigma_{\mathrm{esc}}^2 = 5$,
     - `muon_quintic`: `(6889/2000, -191/40, 4063/2000)`, exact $f(1) = 701/1000$, exact escape root $\sigma_{\mathrm{esc}} = \sqrt{(9550 + \sqrt{11746472})/8126} \in (1.26372, 1.26373)$ (certified in exact integer arithmetic without floating-point drift!),
     - `hermite_quintic`: escape $\sigma_{\mathrm{esc}}^2 = 7/3$, and `rational_variant`: escape $\sigma_{\mathrm{esc}} = 3/2$.
   - `guarded_newton_schulz_step(X, variant: str, per_step_cap: bool = True)`: Exact/float matrix step enforcing repeated per-step Frobenius/spectral pre-cap (which eliminated `100%` of `FP8`/`FP4` escapes `0/96` vs single-cap `17/96` `FP8` and `66/96` `FP4`!).

3. **Low-Bit AdamW Second-Moment $v_t$ Underflow & Step-Amplification Guard:**
   - `adamw_denominator_cliff_audit(v: Fraction, peak_v: Fraction, eps: Fraction, fmt: str) -> AdamWCliffResult`: Exact step-amplification factor $\frac{\sqrt{v} + \epsilon}{\sqrt{\hat v} + \epsilon}$ (working in exact rational bounds) reproducing peak `1`, $\epsilon = 10^{-8}$: `v = 2^-12` gives `INT4/INT8 -> 0` gain **`1,562,501`** vs scaled `FP8`/log gain `1`; `v = 2^-24` gives scaled `FP8 -> 0` gain **`390,641/16`** while log-8 preserves bounded relative gain!
   - `recommend_second_moment_format(v_min: Fraction, v_max: Fraction, eps: Fraction)`: Recommends `log8` vs `FP8` vs `INT8` based on dynamic range (`v_max / v_min`) and zero-underflow threshold (acknowledging honestly that `INT8` beats `log8` on narrow isotropic spectra!).

4. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Deterministic zero-bare-assert verification of every witness above across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Testing, Audits & Shipping
1. Run `pytest tests/test_training_ns_guards.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes (`-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONPATH=.`) on BOTH files.
3. Run `$HOME/.local/bin/aletheia audit-check siliquant/training_ns_guards.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_training_ns_guards.py --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/training-ns-guards` to `origin`, open PR on `Moissanite-Labs/siliquant` via `gh pr create --body-file - <<'EOF'` (`apros` voice), wait up to 90s for CI checks, then `rm -rf $HOME/.cache/aletheia-work/siliquant-training-ns-guards` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_training_ns_guards_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196_199=YES`
- Exact pytest count, self-test check count, verified witness values (`9/16:3/16`, `1/16:29/112`, `701/1000`, `1.26372..1.26373`, `1562501`, `390641/16`)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
