# Independent Non-Author Executable R2 Re-Review: `Moissanite-Labs/siliquant#40`

- **PR:** `Moissanite-Labs/siliquant#40` (`OPEN`, `draft=False`, `MERGEABLE`, `isPrivate=False`)
- **Title:** *"shape: bind and strictly validate codebook receipts"*
- **Author / R2 Follow-Up:** `@orda-aska` / `@ahrazzle`
- **Branch / Exact Audited Head:** `shape/bridge-receipt-hardening` @ `6a58d8193ce8cdd28049c7e04b98091ad41a1e71` *(delta from R1 `980e1f851ca060af76395bd80897db1fed2c6477`: +1 commit, `2` files `+56/-1`)*
- **Exact Git Tree:** `4d8c6cc072dfa49b874547ddca92a5bd93884a4d`
- **PR Base / Live `origin/main`:** PR base `26a5128f58d110abd33969d972d6cdaa1a7104d5`, live `origin/main` `fa5f397f25087c86992b0d9dd12f396368ee2e72` (`git merge-tree --write-tree origin/main HEAD` clean, `rc=0`)
- **Scope Verified (`2` files, `+188/-2` vs base, `GHA_DIFF=0`):**
  - `shape/check_certificate.py` (`M`, `+90/-1`, `sha256: 2941d412a1745d27f98ce8ae8eb5fdc7bacc0873cf0c4fb2c31417ea5d03b4a8`)
  - `shape/test_certified.py` (`M`, `+100/-0`, `sha256: 6ef3c9e3c5c19c9268b995f68ffe33fa3b85f0dd768ac8514c75ff75b12bf662`)
- **Recommended GitHub Review Action:** **`APPROVE`** *(all `4/4` R1 blockers `SQ40-01`..`SQ40-04` are cleanly closed in `shape/check_certificate.py` and independently live-verified; `22/22` `shape.test_certified` + `85/85` `discover shape` pass across all `3` modes `-B`, `-O -B`, `-B -W error`; `0` bare `assert`s, `0` leaks, `0` safety findings; includes `3` crisp non-blocking follow-up notes)*

---

## R1 Blocker Closure Verification (`4/4` CLOSED on `6a58d819`)

1. **`SQ40-01` [CLOSED] — Oversized 5,000-digit strings and `10**5000` integers (`shape/check_certificate.py:38-54`):**
   - `_whole_number` now caps decimal strings at `MAX_WHOLE_DIGITS = 4096` and exact `int`s at `MAX_WHOLE_BITS = 13600`, wrapping `int(value)` in `try/except ValueError`.
   - Live-verified on `G/0`: `codewords = "9" * 5000` returns `['candidate 0: codewords must be an exact whole number']` in both `check()` and `check_bound()`; `sum_sq = 10**5000` returns `['candidate 0: every term must be an exact whole number']` in both `check()` and `check_bound()`. Zero uncaught `ValueError`s.
2. **`SQ40-02` [CLOSED] — Lone UTF-16 surrogate `arm` (`shape/check_certificate.py:79-80`):**
   - `_structure_findings` now validates `candidate["arm"] in CELL` directly before digesting.
   - Live-verified on `G/0`: `arm = "\ud800"` returns `['candidate 0: arm must be a known cell and size an integer']` in `check()` and raises the documented `ValueError("cannot digest an invalid receipt: ...")` in `certificate_sha256()` (no `UnicodeEncodeError`).
3. **`SQ40-03` [CLOSED] — All-zero `top_cube = top_ball = top_cross = 0` and cube-bound consistency (`shape/check_certificate.py:163-164`):**
   - `check()` now rejects both `int(t["top_cube"]) <= 0` and `int(t["sum_sq"]) > size * int(t["top_cube"])`, matching the exact matrix bound `sum_sq <= size * top_cube` from `shape/shapelib.py:530-531`.
   - Live-verified on `G/0`: both `top_cube = top_ball = top_cross = "0"` and `top_cube = top_ball = top_cross = "1"` cleanly return `['candidate 0: the squared weights exceed the cube bound']`.
4. **`SQ40-04` [CLOSED in checker] — Mixed `int`/`str` matrix-identity comparison (`shape/check_certificate.py:168`):**
   - `L168` now normalizes `(c["terms"]["sum_sq"], c["terms"]["count"])` through `_whole_number(...)`.
   - Live-verified on `G/0`: converting candidate `0`'s `codewords` and `terms` to exact `int` while leaving candidates `1..N` as canonical decimal `str` returns `check() == []`.
5. **Bonus R1 Note Addressed (`L40, L69-70`):** Added `MAX_BUDGET_NUMERATOR = 4096`, rejecting `[10**9, 2]` with a structured finding.

---

## Non-Blocking Follow-Up Notes (`3` Small Hardening Items for a Later Pass)

1. **`shape/test_certified.py:264-270` (`test_mixed_integer_and_string_representations`):** Because `certified.pick()` already serializes `codewords` and `terms` as `str` (`type == str`), `str(int(...))` converts `str -> str` rather than mixing `int` and `str`. Converting one candidate's fields with `int(...)` (instead of `str(int(...))`) will make this test fail if `L168` ever regresses.
2. **Bit-length bounds on `pick`, `size`, `budget[0]` (negative), and `budget[1]` (`shape/check_certificate.py:61, 65-70, 79, 142-145`):**
   - `check()` and `check_bound()` already fail closed with clean findings on `pick = 10**5000`, `size = 10**5000`, `budget = [-10**5000, 1]`, and `budget = [1, 10**5000]`. However, calling `certificate_sha256()` directly on those shapes bypasses `_structure_findings` and triggers Python's raw 4,300-digit `ValueError` inside `json.dumps` at `L101` (rather than `"cannot digest an invalid receipt: ..."`).
   - Also, `in_budget()` (`L142-145`) computes `codewords ** (bd * g) <= 2 ** (8 * (bn * g - 16 * bd))` without an upper cap on `size` (`g`) or `budget[1]` (`bd`), so a crafted receipt with large `size` or `budget[1]` can still trigger large exponentiation. Bounding `pick`, `size`, and both `budget` entries in `_structure_findings` (and reducing `num, den` by `math.gcd` or capping `size`/`budget[1]`) would harden direct `certificate_sha256()` and `in_budget()` completely.
3. **Container/string subclasses (`L47, 59, 65, 72, 76, 79, 84, 107`):** `type(...) is dict/list/str` (matching the existing `type(...) is int`) would also reject `dict`/`list`/`str` subclasses (`EvilDict`, `EvilList`, `EvilStr`), and note that `certificate_sha256` treats `int` vs decimal `str` representations as distinct digests (which is fine if documented as digest-significant).

---

## Independently Verified Passing Checks (`6a58d8193ce8cdd28049c7e04b98091ad41a1e71`)

- **Git, Visibility & Mergeability:** `Moissanite-Labs/siliquant` `isPrivate=False`, `HEAD=6a58d8193ce8cdd28049c7e04b98091ad41a1e71`, `TREE=4d8c6cc072dfa49b874547ddca92a5bd93884a4d`, `2` files (`+188/-2`), `GHA_DIFF=0`, clean `git merge-tree --write-tree origin/main HEAD` (`rc=0`).
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** on both `shape/check_certificate.py` and `shape/test_certified.py` (`0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings).
- **3-Mode Test Suites (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`, `-B`, `-O -B`, `-B -W error`):**
  - `python3 <flags> -m unittest shape.test_certified`: **`22/22 OK`** in all `3` modes.
  - `python3 <flags> -m unittest discover -s shape -p 'test_*.py'`: **`85/85 OK`** in all `3` modes.
- **Real `G/0` Receipt:** `check(g0) == []`, `certificate_sha256(g0) == 2afb503bedb75184ada25dbd3023d398655c48fb6257d4998d1a59cbd80be791`, `check_bound(g0, g0_sha) == []`.

---

## Ready-to-Post GitHub Review Body (`APPROVE` on `6a58d819`)

> Independent executable R2 re-review of `6a58d8193ce8cdd28049c7e04b98091ad41a1e71` (tree `4d8c6cc072dfa49b874547ddca92a5bd93884a4d`, `2` files `+188/-2`, `GHA_DIFF=0`, clean `git merge-tree` against `main @ fa5f397f`).
>
> **All `4/4` R1 blockers (`SQ40-01`..`SQ40-04`) verified closed live:**
> - `SQ40-01`: `codewords="9"*5000` and `sum_sq=10**5000` now return structured findings in both `check()` and `check_bound()` (`MAX_WHOLE_DIGITS = 4096`, `MAX_WHOLE_BITS = 13600`).
> - `SQ40-02`: `arm="\ud800"` now returns a finding in `check()` and raises the documented `ValueError("cannot digest an invalid receipt: ...")` in `certificate_sha256()` (no `UnicodeEncodeError`).
> - `SQ40-03`: `top_cube <= 0` and `sum_sq > size * top_cube` are both rejected cleanly (verified against `shape/shapelib.py:530-531` and `G/0`).
> - `SQ40-04`: `L168` normalizes `sum_sq`/`count` via `_whole_number`, and mixed `int`/`str` `G/0` receipts validate (`check() == []`). `MAX_BUDGET_NUMERATOR = 4096` also rejects `[10**9, 2]` cleanly.
>
> **Verification passed across all `3` modes (`-B`, `-O -B`, `-B -W error`):**
> - `shape.test_certified`: **`22/22 OK`** × 3; `discover -s shape -p 'test_*.py'`: **`85/85 OK`** × 3; `G/0` digest `2afb503b...` matches verbatim; `0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings.
>
> **Approving!** Three small non-blocking notes for any future hardening pass:
> 1. In `shape/test_certified.py:264-270` (`test_mixed_integer_and_string_representations`), `C.pick()` already emits strings, so `str(int(...))` keeps both sides as `str`; switching `self.best` to `int(...)` will exercise the actual mixed `int`/`str` path on `L168`.
> 2. Adding bit-length/range caps to `pick`, `size`, `budget[0]` (negative), and `budget[1]` in `_structure_findings` would prevent direct `certificate_sha256()` calls from hitting Python's raw 4,300-digit `ValueError` at `L101` (`check()` and `check_bound()` already return clean findings) and bound `in_budget()` exponent size at `L145` when `size` or `budget[1]` is large.
> 3. Using `type(...) is dict/list/str` (matching `type(...) is int`) would also reject container/string subclasses.
