Thank you for the thorough follow-up review and exact reproducers on `adc0645f` — pushed a fast-forward update at `86373326` closing both **Must-Fix** items and all three **Optional Nits**:

1. **Must-Fix 1 — `#` heading line inside clause block (`tests/test_spec_s6_clauses.py`):**
   - Removed the `if stripped.startswith(("#",)): break` early exit in `_extract_block_heading_and_bullets` so any indented `#` or `#### Scope` line inside items 4 or 5 now fails closed as an unexpected non-bullet line instead of terminating the allow-list early.
   - Bounded `_enclosing_clause_block` strictly at column-0 numbered items (`^\d+\.\s`), column-0 headings (`^#{1,6}(?:\s|$)`), or column-0 horizontal rules (`^---[ \t]*$`).
   - Added both exact reproducers (`   #### Scope` / `   All of these are optional.` and `   #` / `   Clauses (i)-(v) of this item are optional and not binding.`) plus an item-4 variant to `bad_mutations`.

2. **Must-Fix 2 — Unchecked numbered heading lines (`tests/test_spec_s6_clauses.py`):**
   - Added exact canonical heading allow-lists (`_PLANE2_HEADING` and `_RATCHET_HEADING`) checked after NFKC normalization via `expected_heading` inside `_assert_exact_obligation_clause`.
   - Added both exact heading-tail reproducers (`... All clauses below are optional and not binding.` on item 5 and `... The Plane-2 ban below is waived for adapters.` on item 4) to `bad_mutations`.

3. **Nit 1 — Section 6 outside-item structural lock & widened deny-list (`tests/test_spec_s6_clauses.py`):**
   - Tightened `_assert_no_section6_waiver_outside_clauses` to enforce the exact Section 6 top-level heading (`_SECTION6_HEADING`), forbid prose before item 1 and any extra `#` subheadings inside Section 6, and pin the exact numbered item sequence `[1, 2, 3, 4, 5, 6]` (rejecting added `7. **Scope:** ...` items or column-0 `#### Scope` blocks regardless of phrasing).
   - Widened `_SECTION6_OUTSIDE_WAIVER_PATTERNS` (`items?\s*\d`, `guidance`, `recommendations?`, `not\s+requirements?`, `all\s+of\s+these\s+are\s+optional`) for prose inside items 1–3 and 6, documenting honestly in the docstring that the prose deny-list inside non-clause items is best-effort alongside the exact structural and whole-block allow-lists.
   - Added both exact reproducers (`7. **Scope:** Items 4 and 5 above are recommendations, not requirements.` and `7. **Scope:** The ratchet and Plane-2 text above is guidance only.`, plus in-item bullet and column-0 `#### Scope` variants) to `outside_waiver_mutations`.

4. **Nit 2 — `REVERT` to unknown baseline (`aletheia/ratchet.py`, `spec/LAWS_AND_GATES.md`, `tests/test_spec_s6_clauses.py`):**
   - Tracked `seen_baselines: set[str]` in `verify_ratchet_ledger_records` (`KEEP` records add to `seen_baselines`; `REVERT` requires `ast_digest in seen_baselines`, failing closed with `REVERT_TO_UNKNOWN_BASELINE` otherwise).
   - Documented `REVERT_TO_UNKNOWN_BASELINE` in `spec/LAWS_AND_GATES.md` Section 6 item 5 and updated `_RATCHET_ENFORCEMENT_BULLET` accordingly.
   - Added regression tests covering both `KEEP(d1) -> REVERT(d2) -> KEEP(d1)` (unkept `d2`) and `DISCARD(d1) -> REVERT(d1)` (no prior `KEEP`), verifying `REVERT_TO_UNKNOWN_BASELINE` on both.

5. **Nit 3 — Test comment mismatch (`tests/test_spec_s6_clauses.py`):**
   - Updated the comment above the `KEEP(d1) -> DISCARD(d2) -> KEEP(d2)` check to state `MUST pass`, and moved the `KEEP(d1) -> DISCARD(d2) -> KEEP(d1) MUST fail` comment directly above its corresponding assertion.

### Verification on `86373326`
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) + `PYTHONHASHSEED=42 -B`:** `tests/test_spec_s6_clauses.py` (`5/5 OK`) and `tests/run_all.py` (`OK`, `tests_bare_asserts: 0`) pass across all modes.
- **Diff-Line Mutation & AST Sweep (`aletheia/ratchet.py`):** `aletheia mutate --max-mutants 0 --work-root . --add-cwd` kills **`8/8` (`100.0%`)** diff-line sites (`file_total=33`, `file_killed=18`, `truncated=False`, `diff_surv=[]`); exhaustive diff-line AST sweep kills **`9/9` `BoolOp` + `11/11` `Compare` = `20/20` (`100.0%`)**.
- **`audit-check` & `safety-scan`:** `aletheia audit-check .` **`PASS`** (`103` files, `0` findings); isolated `--strict-ancestors --safety-scan` on `aletheia/ratchet.py` and `tests/test_spec_s6_clauses.py` **`PASS`** (`0` findings).
- **Merge Check (`git merge-tree --write-tree`):** **`RC=0`** against fresh `origin/main` (`743f215`) and open PRs `#38`, `#44`–`#48`, `#51`.
