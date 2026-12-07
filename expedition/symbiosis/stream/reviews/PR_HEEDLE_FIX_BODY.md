## Summary

This pull request fixes three boundary and strict-type validation gaps in the draft verifier and Python/JavaScript core (`7 files changed, +178/-13`), keeping `heedle/` and `web/heedle.js` in sync and leaving `vectors/` and `drafts/` unchanged (no valid numerical outputs or valid draft encodings change).

### Changes

1. **Adjacent-only `T1` threshold tolerance (`heedle/draft.py`, `docs/protocol.md`, `tests/test_draft.py`):**
   - Previously, `heedle/draft.py` computed `near = any(abs(tension - t) < 1e-6 for t in (0.3, 0.7))` and skipped `T1` whenever `near` was true. At `tension = 0.7` (zone `knot`) or `tension = 0.7 - 5e-7` (zone `shared`), that allowed a two-zone-lighter `release` gesture to pass `T1`.
   - `heedle/draft.py` now relaxes the required gesture by at most one adjacent zone within `1e-6` of the matching threshold (`knot` -> `hold` near `0.7`; `shared` -> `release` near `0.3`), never allowing `release` near `0.7`.
   - `docs/protocol.md` (line 134) is updated to match this exact adjacent-only rule.
   - Tested in `tests/test_draft.py::Replay.test_t1_boundary_and_strict_type_hardening` (`0.7` with `knot`/`hold` pass and `release` fails `T1`; `0.7 - 5e-7` with `hold` passes and `release` fails `T1`; `0.7 + 1e-5` with `hold` fails `T1`; `0.3` with `release` passes; `0.3 + 1e-5` with `release` fails `T1`).

2. **`shaft_move` / `shaftMove` bounds & zero-eigenvalue guard + `canonicalJson` parity (`heedle/core.py`, `web/heedle.js`, `tests/test_core.py`, `web/test_heedle.mjs`):**
   - `Threading.shaft_move` (`heedle/core.py`) now rejects `bool`, non-integer, and out-of-range shaft indices, as well as shafts with non-finite or non-positive eigenvalues (`lam[i] <= 0.0`), raising `ValueError` instead of dividing by zero or silently using negative indexing.
   - `shaftMove` (`web/heedle.js`) mirrors the same checks, raising `RangeError` for non-integer/out-of-range indices and non-finite or non-positive eigenvalues.
   - `canonicalJson` (`web/heedle.js`) now rejects booleans, `null`, `undefined`, and non-integer numbers, matching `heedle/core.py::canonical_json` (`only integers and strings are hashed`).
   - Tested in `tests/test_core.py::Shafts.test_shaft_move_rejects_out_of_range_and_zero_eigenvalue` and `web/test_heedle.mjs`.

3. **Strict draft type checking and `unpick` payload hygiene (`heedle/draft.py`, `tests/test_draft.py`):**
   - Added `_is_real_number` (rejects `bool`, strings, non-finite floats, and overflowing integers) and recursive `_exact_equal` (checks `type(a) is type(b)`).
   - Used `_exact_equal` for `H3` (`draft["host"]`) and `H4` (`draft["gate"]`), rejecting boolean values such as `cost: True` or `seed: True` that previously passed Python's `True == 1` equality check.
   - Guarded `_close` with `_is_real_number` (preventing `bool`/`str`/`NaN`/overflowing-int acceptance in `G2`, `C2`, `C4`, `K2`), and guarded `C2` (`claim.probes`) and `C3` (`claim.rows`) with `_is_int` so floats equal to the expected integer are rejected.
   - Enforced the rule stated in `docs/protocol.md` ("An unpick has no move, gate or claim") under `U1` by rejecting any `unpick` event carrying `move_b64`, `move_sha256`, `gate`, or `claim`.
   - Tested via new `CASES` entries (`H4` boolean `cost`, `U1` unpick carrying a claim) and `Replay.test_t1_boundary_and_strict_type_hardening` in `tests/test_draft.py`.

## Verification

All checks were run offline with zero network calls on branch `fix/t1-boundary-shaft-rank-and-draft-hygiene` (commit `80806fea3a6a0cfeebe85a4dbc049bcbbfa26828`, signed off with `git commit -s`, rebased cleanly on `main @ d5e42392`):

- `python3 -I -B tests/test_draft.py`: `Ran 7 tests — OK` (also `7/7 OK` under `python3 -I -O -B` and `python3 -I -B -W error`).
- `python3 -I -B -W error tests/test_core.py`: `Ran 25 tests — OK` (run on the exact committed `heedle/core.py` and `tests/test_core.py`, with `Shafts.test_shaft_move_rejects_out_of_range_and_zero_eigenvalue` additionally confirmed `1/1 OK` under `-I -B`, `-I -O -B`, and `-I -B -W error` on the final commit).
- `node --test web/test_heedle.mjs` (Node `v26.13.1`): `21/21 pass, 0 fail` (run on the exact committed `web/heedle.js` and `web/test_heedle.mjs`).
- `python3 -B -W error -m heedle verify drafts/sample-cloth.json`: `cloth/1 draft, 6 events: 4 picks, 1 snaps, 1 unpicks — every root, verdict and witness checks out`.
- `python3 -B -W error -m heedle verify drafts/sample-text.json`: `text/1 draft, 6 events: 4 picks, 1 snaps, 1 unpicks — every root, verdict and witness checks out`.

## AI Assistance Disclosure

Per `CONTRIBUTING.md`, the root-cause analysis, code/documentation edits, regression tests, and local test runs for this pull request were drafted and executed with AI coding assistance and verified against the local Python and Node test suites before submission.
