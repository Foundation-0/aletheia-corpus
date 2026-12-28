## Problem

`load_scheme` and `parse_frac` in `verify_all.py` accept malformed JSON scheme files silently.

1. `isinstance(v, int)` is `True` for `bool`, so JSON `true` parses as integer `1`.

2. `int(x)` on a float column index silently truncates (`0.7` becomes `0`).

3. Negative column indices and duplicate columns within a row are accepted.

4. `parse_frac` calls `str(v)` on non-string, non-int input, so `1.0` and `true` are silently accepted.

5. `assert` statements for dimension/rank validation are stripped under `python -O`.

## Fix

- Use `type(v) is int` instead of `isinstance(v, int)` to exclude `bool`.
- Reject non-string, non-int input to `parse_frac` with `ValueError`.
- Validate that format dimensions and rank are positive integers.
- Validate each sparse row: correct row count, integer column indices in range, no duplicates.
- Replace `assert` with explicit `ValueError` so validation survives `python -O`.

## Testing

Added `test_load_scheme.py` with 3 test cases covering exact rational parsing, CRT bound enforcement under `-O`, and rejection of invalid sparse rows.

All tests pass under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

Before the patch, all 7 malformed input classes were silently accepted. After the patch, all 7 raise `ValueError` and valid input still parses correctly.