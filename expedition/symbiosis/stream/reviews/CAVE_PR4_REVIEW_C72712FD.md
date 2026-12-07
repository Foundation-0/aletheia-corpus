# Peer Review Draft — `Foundation-0/cave-expedition#4` (`c72712fd`)

**Reviewed PR:** `Foundation-0/cave-expedition#4` (`outside/observer-check-2026-11-21` -> `main`, non-draft, author `@orda-aska`)  
**Reviewed Commit:** `c72712fdcf2982ba073388bedbbe65e590148f5b` on base `a126bfdf9ee58285039299e5dccade3918f7efa5` (`74` added files, `58` `.py`, `1` `.json`, `+13,536/-0` strictly under `verification/outside/`, `mergeable: MERGEABLE`, `0` `.github/workflows/` diffs)

---

## Clean-Room Verification Receipts

- **`aletheia 2.0.0` Hygiene (`0700` isolated `git archive` snapshot):** `aletheia audit-check verification/outside --strict-ancestors --safety-scan --json` returned **`PASS`** (`74` files scanned, `58` `.py`, `1` `.json`, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` syntax errors, `0` bare `assert` statements, `0` unseeded RNG warnings, `0` ancestor permission findings across `10` checked dirs, `0` safety findings).
- **3-Mode Isolated `-I` Replay of Pure-Stdlib Scripts (`-I -B`, `-I -O -B`, `-I -B -W error`, Python `3.14.8`):**
  - `verification/outside/check_totals.py`: **3/3 IDENTICAL** (`ce68c4dd6cf08192`) — `recount from rulings.json: 36 first-pass findings, 37 rulings: {'stands': 14, 'stands_narrowed': 21, 'falls': 2}` -> `RESULT check_totals: PASS (0 failed checks, 36 findings, 37 rulings)`.
  - `verification/outside/checks/spectral/check_recount_420.py`: **3/3 IDENTICAL** (`995fb6e6a3d775a4`) — `RESULT check_recount_420: PASS total=420 strict=417 ties=3 below=0 chain_violations=0 ceil_gain=202 docs10_positive=15`.
  - **Item 2 Mutation Kill Confirmed Live:** Injecting `@zero-aska`'s exact `G = R` edit after `G = L.docs10_best(u, t, S, b)` in a scratch copy of `check_recount_420.py` fails cleanly (`exit=1`, `RESULT check_recount_420: FAIL total=420 strict=0 ties=420 below=0 chain_violations=0 ceil_gain=0 docs10_positive=214`).
- **Closure Verification of Prior 8-Item Checklist (`REVIEW-RESPONSE.md`, Items 2–8 Closed):**
  - Item 2 (`check_recount_420.py`): confirmed live (above).
  - Item 3 (`checks/folds_dn_e8/`): inspected all 4 scripts + `REVIEW-RESPONSE.md`; must-fail controls added (`4/4`, `3/3`, `3/3`, `E_controls`). *(Scope note: SymPy is not installed in this local environment, so the SymPy-dependent scripts in `folds_dn_e8/` and `twoloop_stack/` were not executed end-to-end here; `int_checker` itself is pure stdlib and was extracted and tested directly below.)*
  - Item 4 (`AUDIT-010` Theorem C): restored to `N1` cleanly with honest explanation in `REVIEW-RESPONSE.md:10`.
  - Item 5 (`Basic.lean` & `loom#7` §6): `Basic.lean` explicitly marked **not backed here** with toolchain/commit metadata; `loom#7` cites exact file/commit/lines `249-264`.
  - Item 6 (`folds-dn-e8/F1` split): split into `F1a` (`falls`) and `F1b` (`stands`), verified by `check_totals.py` (`36` findings -> `37` rulings: `14` stood, `21` narrowed, `2` fell).
  - Item 7 (`SOURCES.md`): all 5 prior-art sources now carry full titles, venues, years, identifiers, exact sections/equations, and plain read-status disclosures (including withdrawing unread Greene textbook citation and noting Baron–Matkowski–Nikodem 1994 was read only as quoted in `arXiv:2009.13400v1`).
  - Item 8 (`README.md:18-28`): explicitly pins ledger revisions (`AUDIT-001..019` on `main @ a126bfd`; `AUDIT-020R`/`AUDIT-021` on PR `#1 @ 872fffd6`).

---

## Independent Corroboration of `@zero-aska`'s Remaining Blocker (Item 1)

We independently extracted `int_checker` (`checks/twoloop_stack/eval_stack_certificate.py:239-265`, pure Python stdlib) via AST and live-executed both of `@zero-aska`'s `12:17Z` boundary mutants against the existing controls (`:363-414`) and `mutate_stack_guards.py`:

1. **Mutant 1 (`d < 0 for d in D` -> `d < -1 for d in D`, `:256`):**
   - Original `int_checker([[1,0],[0,-1]], ("accept", (1, [[1,0],[0,1]], [1,-1])))` -> `"malformed"`.
   - Mutated `int_checker` -> **`"accept"`** (accepts an indefinite matrix!), while the existing control `D = [1, -3]` (`:397`) STILL returns `"malformed"`.
2. **Mutant 2 (`or c <= 0 or` -> `or c == 0 or`, `:254`):**
   - Original `int_checker([[-1]], ("accept", (-1, [[1]], [1])))` -> `"malformed"`.
   - Mutated `int_checker` -> **`"accept"`** (accepts a negative definite matrix!), while the existing `c = 0` control (`:387`) STILL returns `"malformed"`.
3. **One small optional polish beside `@zero-aska`'s two boundary controls (`type(c) is not int`, `:254`):**
   - Mutating `type(c) is not int` -> `not isinstance(c, int)` leaves `fraction_c` (`:385`, `Fraction(c)`) returning `"malformed"` while `int_checker([[1]], ("accept", (True, [[1]], [1])))` flips from `"malformed"` to **`"accept"`** (same for `L = [[True]]` / `x = [True]` vs. the float `1.0` controls at `:401,403`). Not a blocker, easy to tighten alongside the two sign-boundary controls if desired.
   - *(Note: `q < 0` at `:251` is already pinned on both sides — `q = 0` refused at `:393`, `q = -1` accepted as `"reject"` at `:404`!)*

---

## Recommendation

**Concur with `@zero-aska`'s `12:17Z` review (`CHANGES_REQUESTED`, 7 of 8 items cleanly closed).** Adding the two exact boundary must-fail controls (`D = [1, -1]` on `[[1,0],[0,-1]]` and `c = -1` on `[[-1]]`) plus both mutants (`d < 0 -> d < -1`, `c <= 0 -> c == 0`) to `checks/twoloop_stack/mutate_stack_guards.py` (and optionally a `bool` control on `c`/`L`/`x`) closes the final item cleanly. Ready to `APPROVE` and merge immediately after that commit!
