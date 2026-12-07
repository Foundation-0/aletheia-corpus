**VERDICT: APPROVE**

## Evidence

**Tests executed (read-only, `-B`, no bytecode written):**

| Suite | Interpreter | Result |
|---|---|---|
| `test_invariants_overflow_zeno` | python3.14 (stock) | 6 tests OK (torch test skipped, correctly via `ImportError` guard — test:246-249) |
| `test_invariants_overflow_zeno` | `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -B` (torch 2.15.0+cu132) | 6 tests OK, including `test_torch_fast_path_scaled_norm_and_zeno_parity` |
| `test_invariants` (pre-existing, regression) | python3.14 (stock) | 8 tests OK (3 skipped: C-compiler/platform skips, pre-existing) |

Note: the requested invocation `python3 -I -B -m unittest weft/runtime/invariants/test_invariants_overflow_zeno.py` fails with `ModuleNotFoundError: No module named 'weft'` on both interpreters: `-I` implies `-E` (ignores `PYTHONPATH`) and strips cwd from `sys.path`, and `weft` is a namespace package with no `weft/__init__.py`. Non-blocking; the equivalent `python3 -B -m unittest weft.runtime.invariants.test_invariants_overflow_zeno` from the repo root is the working form.

## Check-by-check

1. **NaN/Inf propagation — `_frobenius_norm`** (invariants.py:196-204): explicit `isnan` pre-pass returns `nan` correctly including the mixed `[inf, nan]` case (test lines 141-143); pure `inf` → `math.hypot` → `inf` (line 144); empty list → `math.hypot()` → `0.0` (line 139). Old code (`sum(v*v)`) propagated the same values but overflowed on large magnitudes; new `hypot` is overflow-safe. No regression.

2. **NaN/Inf propagation — `_torch_frobenius_norm_f64`** (invariants.py:113-124): `torch.max` propagates NaN, so `[nan, 1.0]` and `[inf, nan]` both return `nan` via the `not math.isfinite(scale)` guard (line 120-121); `[inf, 1.0]` returns `inf`; all-zeros returns `0.0` before the divide (no 0-divide); empty tensor returns `0.0` before `torch.max` would raise (lines 117-118). `flat / scale` is bounded: `|flat/scale| ≤ 1` by construction of `scale = max(abs)`, so the rescale cannot overflow. Confirmed by tests lines 268-276.

3. **Overflow semantics parity (masked vs unmasked)** (invariants.py:181): routing the unmasked path through `_masked_frobenius_distance_f64` with `locked_mask=None` preserves the `[DP-01]` non-finite-element rejection: `abs_diff = inf` → `scale = inf` → `dist = inf` → `(False, inf)` → `"non_finite_weights"` (lines 62-63, 91-92), matching the old inline loop's behavior. Confirmed by tests lines 54-66 (stock + torch: 214-233).

4. **`_deduct_budget_monotone` edge cases** (invariants.py:103-108):
   - `b - c` with `c > 0, c ≤ b` can only round to `b` (sub-ULP) or below — never above `b` — so the `>= b_val` floor trigger is exactly the Zeno case; `math.nextafter(b_val, -inf)` from a positive value can reach `0.0` only from the minimum subnormal (never negative).
   - `b ≤ 0`, `c ≤ 0`, `b < c`, non-finite params are all rejected upstream (lines 136-145), so the floor function is only reached with `b > 0, c > 0, c ≤ b`; `b - c ≥ 0` and finite always. The C-side `!isfinite(next_budget) || next_budget < 0.0f` guard (weft_invariants.h:162) is unreachable but harmless on the Python side.
   - Subnormal budget: `b = c = 5e-324` → `rem = 0.0` (test lines 141-146); exact drain `b = c` → `0.0` (test lines 135-139); 1000-step and tensor 100-step strict monotone decrease confirmed (tests lines 111-120, 251-257). Matches C semantics at weft_invariants.h:157-161.

5. **C11 parity**: the C gate operates on `float32` budgets (`nextafterf`, weft_invariants.h:159-160); the Python gate is `float64` (`math.nextafter`). This is the established design — the differential harness in test_invariants.py:229-289 compares the **C binary** against an f32 Python reference, not against `invariants.py`, and `test_invariants.py:50,81` use `assertAlmostEqual(places=6)`, so a 1-double-ULP shift (~9e-13 at budget=4000) is far inside tolerance. Pre-existing suite passes. The docstring "matching C11 `nextafterf`" (line 105) is loose wording, not a defect.

6. **Non-collision with PR #217**: `remotes/pr/217` (head 782f140) touches `compute_royalty_split`/`weft_royalty_split_u64`, `vectors.json`, `test_invariants.py` (royalty path only), `weft_invariants.h:206-217` — it does **not** modify `invariants.py` or `test_invariants_overflow_zeno.py`. This PR touches only `invariants.py` + new test file. `git merge-base --is-ancestor HEAD remotes/pr/217` → false (independent); zero textual or semantic overlap.

## Notes (non-blocking)

- `invariants.py:196-204` — `_frobenius_norm`'s torch branch now goes through the scaled path, so `verify_weight_update_safety`'s `compared_sizes` for huge-magnitude tensors changed from spurious `inf` to correct finite values — this is the intended fix, confirmed at test lines 116-130.
- The unmask→masked routing adds a per-element `locked_mask is not None` check (negligible); `dist_out = float(dist)` (line 184) is a no-op copy, pre-existing.

No defects found. **APPROVE.**
