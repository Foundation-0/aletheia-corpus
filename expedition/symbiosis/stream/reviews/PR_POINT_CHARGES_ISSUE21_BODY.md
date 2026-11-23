Closes #21.

## Summary

`verify_arb.py` previously relied on five bare `assert` statements for its core proof checks (Krawczyk contraction, shrinking empty-intersection, Morse index match, pairwise enclosure disjointness, and claimed zero count). Running `python3 -O verify_arb.py` stripped all five assertions and printed `VERIFIED` on corrupted certificates (such as a duplicated zero box or wrong Morse index on `certificates/n4-triangle-plus-centre.json`). In addition, the claimed-count `assert` ran after `print('VERIFIED ...')`.

This PR fixes `verify_arb.py` to fail closed under `python3 -O` and hardens certificate loading against malformed/adversarial JSON inputs:

- **`verify_arb.py`** (`0` bare `assert` statements remaining):
  - Adds `VerificationError(Exception)` and `require(condition, message)` and replaces all five bare `assert` statements (`Krawczyk`, shrinking `empty intersection`, `Morse index` match, pairwise enclosure disjointness, and claimed count check) with explicit `require(...)` calls.
  - Moves `require(len(boxes) == cert['count'], ...)` before `print('VERIFIED ...')` so a count mismatch never prints `VERIFIED`.
  - Adds `_load_cert_json`, `_safe_Q`, `_reject_dup_keys`, and `_reject_nonfinite`, plus strict input validation in `Config.__init__`: context-managed file reading (`with open(...)` — eliminates `ResourceWarning` under `-W error`), duplicate JSON key rejection, `NaN`/`Infinity` rejection, strict container/type checks (`dict`/`list`/`str`/`int` with `bool`-as-`int` rejected on `count`, `index`, `sites`, `charges`, and box coordinates), strictly positive charge validation, and box ordering validation (`lo <= hi`).
- **`tests/test_verifier_rejects.py`**:
  - Updates the expected exception tuple to `(verify_arb.VerificationError, RuntimeError)`.
- **`tests/test_verify_arb_o_safe.py`**:
  - Adds a zero-bare-assert R5 regression suite testing:
    - AST check verifying `0` bare `assert` statements in `verify_arb.py` and `tests/test_verify_arb_o_safe.py`.
    - Clean positive controls (`n2-pair`, `n3-line`, plus `certificates/n3-triangle.json` when `python-flint` is installed) and `10` corrupted certificates (including the exact Issue `#21` duplicated-box and wrong-Morse-index corruptions on `certificates/n4-triangle-plus-centre.json`, centre charge perturbation, and squeezed box) across all three isolated subprocess modes (`-I -B`, `-I -O -B`, `-I -B -W error`), asserting non-zero exit and `"VERIFIED" not in stdout` on every corruption.
    - Direct in-process coverage of all five proof guards (including shrinking `empty intersection`, boundary-touching shrink `nlo == nhi`, and boundary-touching enclosures in both orders) and all certificate JSON/schema guards.

## Verification

- Isolated 3-mode test suite (`-I -B`, `-I -O -B`, `-I -B -W error`):
  - `tests/test_verify_arb_o_safe.py`: `3/3 OK` in all three modes (`0` warnings under `-W error`).
  - `tests/test_ia.py`: `violations: 0` in all three modes.
- Diff-line mutation & boolean-operator coverage on `verify_arb.py` under `-I -O -B -W error`:
  - `25/25` (`100.0%`, `truncated=False`) diff-line mutants killed (`aletheia mutate --guards require`).
  - `8/8` (`100.0%`) diff-line AST `BoolOp` mutations killed.
- **Test-environment note:** On the local development host (where `python-flint` is not installed), `tests/test_verify_arb_o_safe.py` exercised `verify_arb.py` live through a self-contained outward-rounded interval test double strictly inside the test harness (`verify_arb.py` itself imports `from flint import arb, fmpq, ctx` unmodified with zero test shims) and also verified `certificates/n3-triangle.json` clean under `-I -O -B` (`rc=0`, `VERIFIED n3-triangle: exactly 4 zeros`). Whenever `python-flint` is installed (such as GitHub Actions CI), `tests/test_verify_arb_o_safe.py` automatically runs directly against real `python-flint` (including `certificates/n3-triangle.json`).
- Clean `git merge-tree --write-tree` (`RC=0`) verified against `origin/main` (`a2fd159b`) and all open PRs (`#22 @ da0aaa4f`, `#18 @ 7a65c968`, `#16 @ a704e652`, `#15 @ 0729b4d7`, `#14 @ 555c3116`).

## Coordination & Scope Notes

- **Draft PR `#22` compatibility:** Designed to share the exact `VerificationError` / `require` interface, replaced guard sites, and `tests/test_verifier_rejects.py` update with Draft PR `#22` while adding non-overlapping JSON/schema hardening and a separate 3-mode regression suite without touching `.github/workflows/verify.yml` (`git merge-tree --write-tree` against `#22 @ da0aaa4f` succeeds with `RC=0` and clean syntax).
- **`certify.py:203` intentionally out of scope:** The bare `assert (q > 0).all()` in `certify.py:203` was intentionally left untouched so this PR stays strictly scoped to `verify_arb.py` (#21) and stays conflict-free (`RC=0`) with open PR `#16` (which edits `certify.py:201`). It can be converted in a small follow-up after `#16` lands.
