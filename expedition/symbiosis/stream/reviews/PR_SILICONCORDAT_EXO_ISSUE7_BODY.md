Closes #7.

## Summary

Replaces thousandths (`round(scale * 1000) / 1000`) scale conversion in `exo.bridge.scale_to_rational` with an **exact round-down IEEE-754 binary32 dyadic rational** `(scale_num, scale_den)` so the exact rational certified by `warp` and the 32-bit `float` applied by `llama-server` are identically the same number, never exceeding the route's requested scale and eliminating the deadband at `0.0005`.

### Problem Reproduced (Pre-Patch on `cb78b86`)
- `0.2004 -> (200, 1000)` (down), `0.2006 -> (201, 1000)` (rounded **up** above requested scale), `0.0005 -> ValueError` (rounded to zero).
- For `k` in `1..1000`, `503/1000` nearest IEEE-754 binary32 values sit **strictly above** `k/1000` (so `llama-server` applied a slightly larger float32 scale than `warp` certified).

### Changes
- **`src/exo/bridge.py`**
  - Added `_require_strict_scale(scale, *, allow_zero=False)`, `_is_exact_f32_rational(num, den)`, and `_floor_to_exact_f32(exact_value)` (pure Python stdlib `struct` + `fractions.Fraction`).
  - Updated `scale_to_rational(scale, *, denominator=None)` (and defaulted `scale_denominator: Optional[int] = None` in `build_warp_adapter_bundle` and `build_warp_bundles_for_route`):
    - **Strict input typing & domain:** Enforces exact built-in `int` or `float` (`type(scale) in (int, float)`), rejecting `bool`, hostile `int`/`float` subclasses, `Fraction`, `Decimal`, and non-numerics with `TypeError`; rejects `NaN`, `±Inf`, `<= 0` (including `-0.0`), binary32 underflow-to-zero (`< 2^-149`, e.g. `0.75 * 2^-149`, `1e-50`), and binary32 overflow strictly above `FLT32_MAX = (2^24 - 1) * 2^104` (e.g. `FLT32_MAX + 1`, `math.nextafter(float(FLT32_MAX), inf)`, `1e39`, `1 << 128`, `10**400`) with `ValueError` rather than saturating.
    - **Default (`denominator=None`):** computes the largest positive finite IEEE-754 binary32 value `<= Fraction(scale)` within `[2^-149, FLT32_MAX]` (using exact binary32 bit-order step-down when round-to-nearest-even rounds upward) and returns `f32_val.as_integer_ratio()`, guaranteeing:
      1. `scale_num > 0`, `scale_den > 0`, `math.gcd(scale_num, scale_den) == 1` (reduced coprime pair),
      2. `scale_den` is an exact power of two (dyadic rational),
      3. `Fraction(scale_num, scale_den) <= Fraction(scale)` (never above requested route scale),
      4. `Fraction(float32(scale_num / scale_den)) == Fraction(scale_num, scale_den)` and exact JSON round-trip (`0` upward float32 overshoot in `llama-server`).
    - **Explicit `denominator`:** requires an exact positive power-of-two `int` (rejecting non-powers-of-two such as `1000` with `ValueError` and `bool`/subclasses/non-`int` with `TypeError`), floors via exact integer arithmetic `(exact_scale.numerator * den) // exact_scale.denominator`, reduces to lowest terms, and verifies exact binary32 representability.
  - Updated `build_warp_bundles_for_route` to validate `entry["scale"]` via `_require_strict_scale(entry["scale"], allow_zero=True)` with **zero `float()` coercion** before skipping exact zeros (`0`, `0.0`, `-0.0`) and forwarding `raw_scale` directly to `build_warp_adapter_bundle`, closing `bool` acceptance (`True -> (1, 1)`), `Fraction`/`Decimal` double-coercion overshoot and silent underflow skip (`Fraction(1, 10**400)`), negative/non-finite bypasses, and raw `OverflowError` on `10**400`.
- **`tests/test_bridge_scale.py` (new) & `tests/test_client.py`**
  - Added dedicated zero-bare-assert R5 regression suite (`tests/test_bridge_scale.py`, `6` test methods) verifying `@orda-aska`'s exact cases (`0.2004 -> (1681077, 8388608)`, `0.2006 -> (6731019, 33554432)`, `0.0005 -> (4294967, 8589934592)`, `0.1`, `0.2 -> (3355443, 16777216)`, `0.3`, `0.4`, `0.5 -> (1, 2)`, `0.75 -> (3, 4)`, `1.0 -> (1, 1)`), exhaustive `1..1000` thousandths & `1..1024` dyadic sweeps, subnormals (`2^-149`, `2^-140`), exact `FLT32_MAX` / `FLT32_MAX + 1` / `nextafter` overflow and underflow boundaries, explicit power-of-two grid (`denominator=1024` -> `0.2006 -> (205, 1024)`), hostile `EvilInt`/`EvilFloat` subclass and `bool`/`Fraction`/`Decimal` rejection across both `scale_to_rational` and `build_warp_bundles_for_route`, non-finite/negative/overflow route-dispatch rejection, and end-to-end `build_warp_bundles_for_route` dispatch parity.
  - Updated `tests/test_client.py` exact expectations for reduced coprime dyadic rationals (`0.75 -> (3, 4)`, `1.0 -> (1, 1)`).

### Verification
- **Full test suite (`-B`, `-O -B`, `-B -W error`):** `PYTHONPATH=src python3 <flags> -m unittest discover -s tests` -> **`46` tests (`44` passed, `2` sibling-env skipped)**, `0` failures, `0` warnings.
- **Isolated `-I` 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`):** `python3 <flags> tests/test_bridge_scale.py` -> **`6/6` passed** in all 3 modes.
- **Mutation testing (`aletheia v2.0.0 mutate --max-mutants 0`, under `-O -B`):** `src/exo/bridge.py` -> **`22/22` (`100.0%`) KILLED**, `0` survived (`truncated=False`).
- **Static & safety hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on `src/` (`11` `.py` files, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings) and `tests/test_bridge_scale.py` (`0` `.github/workflows/` changes).
- **Merge compatibility with Issue `#8` fix branch:** Verified conflict-free (`git merge-tree --write-tree` exit `0`, zero overlapping hunks).
