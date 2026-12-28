## Problem

The z2 (mod-2) reduction in `src/schemes/scheme.py` produces incorrect results for rational coefficients.

1. In `__init__` with `z2=True`, `abs(x) % 2` on a `Fraction` returns the fraction itself when its value is below 2. For example, `abs(Fraction(-1, 3)) % 2` gives `Fraction(1, 3)`, not `1`.

2. In `to_z2`, `abs(int(coeff * den)) % 2` silently truncates. For `Fraction(1, 2)` with `den=1`, the result is `0`. But `1/2` has an even denominator and cannot be reduced modulo 2.

3. `to_z2` checks that `den` is odd but does not check individual coefficients for even denominators.

## Fix

- Add a `_mod_two` helper that checks the denominator is odd and reduces the numerator modulo 2, raising `ValueError` for even denominators.
- Use `_mod_two` in `__init__` for z2 reduction instead of `abs(x) % 2`.
- Simplify `to_z2`: any odd scale factor is congruent to 1 modulo 2, so pass coefficients directly and let `__init__` handle reduction via `_mod_two`.

## Testing

Added `tests/test_mod_two.py` with 3 test cases covering odd-denominator reduction, even-denominator rejection, and the existing `den` parity check.

All tests pass under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

Before the patch: `Fraction(-1,3)` in z2 mode gave `Fraction(1,3)` instead of `1`; `Fraction(1,2)` was silently truncated to `0`. After the patch: odd-denominator fractions reduce correctly, and even-denominator fractions raise `ValueError`.