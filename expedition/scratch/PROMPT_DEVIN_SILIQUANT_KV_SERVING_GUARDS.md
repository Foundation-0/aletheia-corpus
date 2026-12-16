# Task: Production Exact-Operator KV, Loop-Dropout, Rotated-PSD & Carry Guards for `Moissanite-Labs/siliquant`

You are implementing a clean, standalone, production-ready Python library module + unit test suite in **`Moissanite-Labs/siliquant`** (note: canonical repo is `Moissanite-Labs/siliquant`, NOT `siliconcordat/siliquant`).

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PR `#196`:**
   - First inspect `gh pr view 196 --repo Moissanite-Labs/siliquant --json files` to see every file touched by `#196` (notably `siliquant/exact_guards.py` and `tests/test_exact_guards.py`).
   - Do **NOT** modify ANY file touched by PR `#196`! Create strictly disjoint new files:
     - `siliquant/kv_serving_guards.py`
     - `tests/test_kv_serving_guards.py`
     - (Optional) `docs/KV_SERVING_GUARDS.md`
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Zero heavy ML runtime dependencies required to import `siliquant/kv_serving_guards.py` (standard library `fractions`, `math`, `dataclasses`, `typing` only!). Zero bare `assert` statements in `siliquant/kv_serving_guards.py` AND in standalone verifier execution (for `pytest` tests, either use `unittest`/`if not ...: raise AssertionError(...)` or verify tests pass under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — using `if not ...: raise AssertionError(...)` ensures 100% `-O` parity!).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant-kv-serving-guards`, checkout new branch `feat/kv-serving-stability-guards` from `main`, push and open PR, wait briefly for CI, then `rm -rf $HOME/.cache/aletheia-work/siliquant-kv-serving-guards` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml10_pd_disagg_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_sleep_paper_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards_receipt.txt`

## Exact Module API Specification (`siliquant/kv_serving_guards.py`)
Design clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float-safe wrappers for four production stability guards:

1. **Paged-KV Admission & PD-Disaggregation Blocking Flow-Shop Guard:**
   - `check_pd_progress(capacity_pages: int, request_pages: Sequence[int]) -> PDProgressResult`: Exact deadlock-freedom condition $K \ge \max_i w_i$ (minimal counterexample when violated).
   - `pd_tbt_win_boundary(theta: Fraction | float, gamma: Fraction | float) -> PDTBTResult`: Exact TBT win condition $\theta < 1 - 1/\gamma$ for split ratio $\theta$ and speedup factor $\gamma$, plus active split optimality bracket check.
   - `dp_paged_kv_admission(capacity: int, requests: Sequence[tuple[int, Fraction | float]]) -> PagedKVAdmissionResult`: Exact integer DP admission (0 capacity overflow) returning optimal feasible subset, utilization, and exact comparison against naive nearest/floor rounding.

2. **Weight-Tied Loop-Dropout Second-Moment Stability Guard:**
   - `loop_dropout_second_moment_guard(eigenvalues: Sequence[complex], dropout_p: float) -> LoopDropoutGuardResult`: Exact second-moment spectral radius $\rho_2 = \max_z (1 + 2\operatorname{Re} z + |z|^2 / (1 - p))$ and exact maximum safe dropout ceiling $p_{\max} = 1 - \max_z |z|^2 / (-2\operatorname{Re} z)$ (handling boundary cases $\operatorname{Re} z \ge 0$ cleanly as unstable).
   - `damped_dropout_scale_clamp(dropout_p: float, eta: float) -> Fraction | float`: Exact sharp variance-safe scale clamp $s^* = \min(1/(1-p), (2 - \eta/2)/(2 - \eta))$, plus exact rational implementation `damped_dropout_scale_clamp_exact(p: Fraction, eta: Fraction) -> Fraction`.

3. **Rotated Low-Bit Quantization PSD Cliff Guard:**
   - `rotated_2x2_psd_cliff_check(a: Fraction | float, b: Fraction | float, d: Fraction | float, quantizer: Callable) -> RotatedPSDResult`: Exact $2\times 2$ quantized non-PD condition $R(B)^2 \ge R(A)R(D)$ (strict PD iff $R(A)>0, R(D)>0, R(B)^2 < R(A)R(D)$) with built-in exact symmetric uniform `INT2`/`INT3`/`INT4` and `FP4 E2M1` quantizers plus exact `INT2` critical rotation tangent boundary $\tan\delta_{\mathrm{crit}} = 15 - \sqrt{209}$ witness check.

4. **Aligned Carry Winner-Set Invariance Guard:**
   - `aligned_carry_bit_width(b: int, f: int, g: int) -> int` and `verify_carry_winner_invariance(...)`: Exact carry-safe unsigned integer bit width $B = b + f + g$ guaranteeing exact top-1 / winner-set preservation across binary-jet / multi-precision quantization menus where naive $b + f$ truncation flips winners or breaks top ties.

5. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Runs an exact deterministic verification suite verifying all four guard families across boundary cases, counterexamples, and rational invariants with zero bare `assert`s.

## Testing, Audits & Shipping
1. Run `pytest tests/test_kv_serving_guards.py` (using repo's python/venv or `$HOME/.venvs/aletheia-gpu/bin/python3` if needed, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes on both `siliquant/kv_serving_guards.py` and `tests/test_kv_serving_guards.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.`).
3. Run `$HOME/.local/bin/aletheia audit-check siliquant/kv_serving_guards.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_kv_serving_guards.py --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/kv-serving-stability-guards` to `origin`, open PR on `Moissanite-Labs/siliquant` via `gh pr create --body-file - <<'EOF'` (`apros` voice). Wait up to 120s for GitHub Actions CI checks and record exact status.
5. Delete `$HOME/.cache/aletheia-work/siliquant-kv-serving-guards` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_kv_serving_guards_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196=YES`
- Exact test count, self-test check count, key boundary verification numbers
- `DEVIN_RW_NATIVE_PUSH=YES|NO`, `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
