# Blinded External Panel Critiques Archive — `ahrazzle/soko` PR 3 R2 (`2026-12-05`)

- **Target:** `ahrazzle/soko` local branch `pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` (delta `7f30d25b..c7f972ed`)
- **Blinded Prompt:** `sha256:631980814a07ee58eeb0bff0ddcceaf2b3b2a265519cba51d93b6517dd40d18f` (`4249 B`, `0` model/vendor/tier/CLI/host-path tokens, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)
- **Panel A (`hermes` / `deepseek/deepseek-v4.1-flash-1017`):** `111.8s`, `rc=0`, `log=8741 B`, `sha256:83dfd50fc8166aaced383bd5bc95df584c1761b0e4dffab0ce73b9ced969a67b`, `homing=ORBITING p_fail=0.29 score=+0.42`
- **Panel B (`vibe` / `mistral-large-4-0`):** `33.6s`, `rc=0`, `2` assistant turns, `9` `file_system.read_file` effects (`0` writes/bash), `log=98820 B` (`sha256:279c1147fbf89ad520a0c7e725b008c870c9bd800c6bd0ff4fd06b4c9c969b22`), `extracted=3730 B` (`sha256:27fd54a582e5b4950c8bf1f8addca38f5804e450e2ac80cc04caf8332540227e`), `homing=CONVERGING p_fail=0.14 score=+0.72`

---

## Blinded Prompt (`PROMPT_BLIND.md`)

`````markdown
Read multiple files in parallel batches per turn via read_file ONLY; NEVER invoke bash/shell, file editing, or write tools. Work strictly as an independent adversarial reviewer on the read-only snapshot files in your working directory.

# Independent R2 Pre-Push Audit: `pr/rescue-confident-euler` (`c7f972ed`)

You are auditing the Round-2 (R2) delta (`7f30d25b..c7f972ed`) and affected files for a public GitHub pull request (`ahrazzle/soko`, PR 3: `pr/rescue-confident-euler` targeting `main`, `requires-python = ">=3.10"`).

## Snapshot Manifest (Read All 9 Files in Parallel Batches)
All files live inside the current working directory (`1,037` lines total):
1. `DELTA_R1_TO_R2.patch` (`203` lines) — `git show --stat --patch 7f30d25b..c7f972ed`
2. `BRANCH_SUMMARY.txt` (`80` lines) — commit log and `--diff --stat` of `main..c7f972ed`
3. `experiments/cold_start_macro/plan.py` (`90` lines) — full R2 file
4. `experiments/cold_start_macro/README.md` (`97` lines) — specification of `plan.py` directives
5. `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py` (`45` lines) — full R2 file
6. `tests/test_cold_start_plan_and_receipts.py` (`143` lines) — new R2 regression test suite
7. `tests/test_route_lineage.py` (`99` lines) — existing PR 3 test suite
8. `pyproject.toml` (`25` lines) — project metadata (`requires-python = ">=3.10"`)
9. `SOKO_PR_PACKAGE.md` (`255` lines) — PR staging package (focus on line 17 and Section 4, lines 133-174)

## Audit Scope & Adversarial Checks
Verify whether BOTH Round-1 P1 blockers are cleanly closed with zero regressions or new defects:

1. **P1-1 Closure (`experiments/cold_start_macro/plan.py`):**
   - Confirm `'P~F'` is removed from the module docstring (`plan.py:1-3`) and aligns with `experiments/cold_start_macro/README.md:84-91`.
   - Adversarially trace `Plan.run()` (`plan.py:67-83`) against invalid inputs: `'P~F'`, `'F?1'`, `'F'`, `'Z: R'`, `'Q>1,2'`, `'F>1'`, `'F>1,2,3'`, `'F>a,b'`, `'F:'`, `'F: R X'`, and multi-line scripts with an invalid second line. Confirm fail-closed `ValueError` with zero silent fallthrough. Note any remaining non-blocking edge cases accurately.

2. **P1-2 Closure (`evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py`):**
   - Confirm the PEP 701 (Python 3.12+-only) nested same-quote f-string at line 26 is replaced so the entire file parses cleanly on Python 3.10, 3.11, 3.12, and 3.14 (`pyproject.toml:10`).
   - Check EVERY line (`1-45`) for any remaining Python 3.11/3.12+-only syntax (nested f-strings, outer quote reuse inside `{...}`, backslashes inside `{...}`, `except*`, `type X = ...`) and confirm stdout behavior on line 27 is unchanged.

3. **Regression Tests (`tests/test_cold_start_plan_and_receipts.py` & `tests/test_route_lineage.py`):**
   - Confirm `0` bare `assert` statements (all checks use `unittest.TestCase` methods so assertions remain active under `python3 -O`).
   - Check whether tests are genuinely non-vacuous, cover isolated `-I` imports (`ROOT` on `sys.path`), exercise both `plan.py` and `receipts_analysis.py` end-to-end, and whether the AST PEP-701 check in `test_no_pep701_fstring_syntax` has any edge-case weaknesses or false positives/negatives.

4. **Public Hygiene & PR Description (`DELTA_R1_TO_R2.patch`, `BRANCH_SUMMARY.txt`, `SOKO_PR_PACKAGE.md`):**
   - Check all R1->R2 modified/added code and the PR 3 title/body (`SOKO_PR_PACKAGE.md:133-174`) for ANY host paths (absolute user home or workstation checkout paths), secrets/tokens, or internal tracking/workflow identifiers.
   - Check whether `SOKO_PR_PACKAGE.md` line 17 and Section 4 (`133-174`) match `c7f972ed` (`67` files, `tests/test_cold_start_plan_and_receipts.py`) or carry stale R1 metadata (`7f30d25b`, `66` files) that should be refreshed before creating the PR.

## Required Output Format
Be concise, cite exact `file:line` references for every claim, and end with:
- Itemized findings grouped strictly under `P0` (critical blocker / secret or path leak / broken behavior), `P1` (must fix in the PR branch before pushing), and `P2` (non-blocking polish or staging doc sync).
- Exact summary line: `COUNTS: P0=<n> | P1=<n> | P2=<n>`
- Exact verdict line: `VERDICT: CLEAR_FOR_PUBLIC_PR` or `VERDICT: FIX_REQUIRED`
`````

---

## Panel A (`hermes` / `deepseek/deepseek-v4.1-flash-1017`) Verbatim Output

`````markdown
Verified against the 9-file snapshot (1,037 lines). No shell, no writes; all conclusions below are from reading the files. Static analysis only — I could not execute the suites, so the 3.10/3.11 parse claims are by inspection, not by interpreter run. `soko_mcp/oracle.py`, `docs/iii21-anatomy.md`, and `experiments/cold_start_macro/known_answer.py` are not in the snapshot, so oracle.step() semantics on unknown key characters and any remaining `P~F` references in those files are unverified.

CHECK 1 — P1-1 (plan.py) — CLOSED
- `plan.py:1-3` docstring now reads only "F: RRRD", "F>12,3", "# comments". No `P~F`. This matches `README.md:84-91` (only `F:` at :88 and `P>` at :89). README never documented `~`, so nothing needed removing there.
- Root cause was real: pre-R2 `run()` had `if rest.startswith(':') / elif rest.startswith('>')` with no `else`, so `P~F` fell through silently and appended an empty-delta log row. `plan.py:80-81` now closes it.
- Adversarial trace of `plan.py:67-83`:
  - `P~F` → h='P' in ACT, rest='~F' → else → ValueError (`:80-81`), route/log untouched.
  - `F?1` → else → ValueError.
  - `F` → rest='' → else → ValueError.
  - `Z: R` → hero guard `:72-73` → ValueError (better than the old 7-press RuntimeError path).
  - `Q>1,2` → hero guard → ValueError.
  - `F>1` → `:79` map/unpack → ValueError ("not enough values to unpack").
  - `F>1,2,3` → `:79` → ValueError ("too many values").
  - `F>a,b` → `:79` int() → ValueError.
  - `F:` / `F: ` → h valid, `rest.startswith(':')` true, `rest[1:].strip()` empty → switch() runs, zero presses, log row `("F:", "")`. Accepted, no error (edge case, not silent on a bogus grammar, but not fail-closed either).
  - `F: R X` → `:77` forwards 'R', ' ', 'X' to `press()`; whether ' ' and 'X' are rejected depends on `oracle.step()` (not in snapshot).
  - `"F: R\nF?1"` → line 1 applied (route `"R"`, one log row), then ValueError on line 2. Fails closed by exception, but `run()` is not atomic — partial state remains for a caller that catches.
- Net: no silent fallthrough for any documented-invalid directive; the residual items are edge-case polish, not blockers.

CHECK 2 — P1-2 (receipts_analysis.py) — CLOSED (static)
- `receipts_analysis.py:26` `", ".join(f"{a} {h['total_passed']}/{h['total_count']}" ...)` — double-quoted outer, single-quoted keys inside braces: legal on 3.10/3.11. `:27` is a plain f-string. The removed line (`DELTA_R1_TO_R2.patch:20`) was the only PEP 701 construct (single-quote outer with single-quote keys inside braces).
- Line-by-line scan 1-45: no `except*`, no `type X = ...`, no backslash inside `{...}`, no same-quote nesting. Notable non-issues: `:25` set comprehension sits in a list comp, not in braces; `:30`/`:44` are plain strings, with the regex raw-string at `:44` outside any f-string; the dict comprehension at `:37-38` is a separate `print()` argument, not inside the f-string.
- Stdout unchanged: same `arms.items()` order, same separator and per-arm formatting, same prefix (`:27`), so the string is byte-identical to R1.

CHECK 3 — Regression tests
- 0 bare `assert` in either file. All checks use `self.assert*`: `tests/test_cold_start_plan_and_receipts.py:21,25,26,27,33,35,36,52,57,59,137,139`; `tests/test_route_lineage.py:32,33,35,36,37,44,45,50,51,63,68,69,70,74,87,91,95`.
- Non-vacuous: `tests:23-27` drives the real oracle and BFS and pins `active()==("F",(2,1))` / route `"RL"` (consistent with `SOKO_PR_PACKAGE.md:145`); `tests:65-139` runs the whole 45-line receipts script via `[sys.executable, "-I", "-B", SCRIPT, td]` (`:131-136`) and asserts rc plus first stdout line, so every line 26-45 must execute.
- `-I` safety: `tests:10-14` inserts `ROOT` before importing `experiments.*`; `plan.py:8-10` inserts `REPO_ROOT` before `soko_mcp.*`.
- AST guard weaknesses (`tests:44-63`): (a) flags any nested `JoinedStr`, including legal pre-3.12 nested f-strings with different quotes — false positive; (b) on ≤3.11 `get_source_segment` for `FormattedValue` can be unreliable, making the `:57`/`:59` checks vacuous; (c) `outer_quote = seg.lstrip(...)[:1]` (:53) collapses triple-quoted strings to one char and over-flags; (d) both compat tests can only fail on ≤3.11, so they prove nothing on 3.12/3.14.
- `tests:20-21` reads `plan.__doc__`, which is `None` under `-OO` (docstrings stripped), so that test is guaranteed-pass there; it also guards only the docstring, not `README.md:84-91`.

CHECK 4 — Hygiene / PR description
- R2-added code is clean of host paths, tokens, and secrets. `plan.py:8` uses `Path(__file__).resolve().parents[2]`; the tests derive `ROOT` (`tests:10`). `DELTA_R1_TO_R2.patch` and `BRANCH_SUMMARY.txt` contain no paths.
- PR 3 title/body (`SOKO_PR_PACKAGE.md:150-174`) has no host paths or credentials. One internal-process phrase survives: "Includes the second reviewer's corrections" (`:163`).
- Stale: the package still describes R1. Line 17 says tip `7f30d25b...`, `66` files, `+18,819`, "7-commit cherry-pick", `66/66` audit-check. Actual tip is `c7f972ed92ce...` (`DELTA:1`, `BRANCH_SUMMARY:2`), `67` files, `18,967` insertions (`BRANCH_SUMMARY:78,80`), 9 commits (`BRANCH_SUMMARY:2-10`). Section 4 repeats it: `:133` old SHA, `:137` "66 files ... 7 linear commits + 1 portability fix", `:141` describes only the 7f30d25 fix, `:144-148` receipt omits `tests/test_cold_start_plan_and_receipts.py`. Body `:159` "66 added files", `:161` "seven non-merge commits ... one small portability fix", `:164` "8 unit tests" (now 8 lineage + 5 new = 13).

FINDINGS

P0: none.
  No path/secret leak in the push payload; no broken behavior found in the R2 delta.

P1: none.
  Both R1 blockers are closed in code, and nothing in the delta breaks `tests/test_route_lineage.py` (untouched) or the documented directives.

P2:
  1. Stale PR-3 staging metadata must be refreshed before `gh pr create`. `SOKO_PR_PACKAGE.md:17,133,137,141,144-148,159,161,164` reference `7f30d25b`, 66 files, +18,819, 9→8 commits, and omit the R2 commit and the new 5-test suite. Actual: `c7f972ed`, 67 files, +18,967 (`DELTA:1,9-10`; `BRANCH_SUMMARY:78,80`). The public body would misdescribe its own diff and leave the fail-closed fix undocumented.
  2. `plan.py:75-77` accepts `F:` and `F: ` as a switch-plus-zero-keys no-op and logs `("F:", "")` — not strictly fail-closed. Reject an empty key list if the intent is total strictness.
  3. `plan.py:79` fails closed on `F>1`, `F>1,2,3`, `F>a,b` only via generic unpack/int `ValueError` with misleading messages ("not enough values to unpack"). Worth an explicit arity/`int` guard with a directive-shaped message. None of these malformed arrow forms are exercised by `tests:29-36` (which covers only `P~F`, `F?1`, `F`, `Z: R`).
  4. `run()` is not atomic: a multi-line script whose later line is invalid leaves `route`/`log` mutated before raising (`plan.py:67-83`; `tests:29-36` only tests single-line rejects, so this is unguarded).
  5. `plan.py:77` does not validate key characters. `F: R X` forwards ' ' and 'X' into `route`; whether that is a silent no-op or a crash is determined by `oracle.step()`, which is outside this snapshot. A whitelist of `UDLRA` would make this locally decidable.
  6. Compat-guard limits: `tests:44-63` has a false positive on legal pre-3.12 nested f-strings, may be vacuous on ≤3.11 due to `FormattedValue` source segments, and over-flags triple-quoted strings (:53). `tests:20-21` is vacuous under `-OO` and does not guard `README.md`. Neither compat test can fail on 3.12/3.14, so the 3.10 guarantee rests on CI having a 3.10 leg — the receipt (`SOKO_PR_PACKAGE.md:144`) shows only `test_route_lineage.py` 8/8 x3 and never a 3.10 run of the new suite.
  7. The local-only package carries a workstation path and internal workflow names — `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`:6,240,243`), `aletheia audit-check` (`:17,40,99,148`), "blinded council" (`:238`). Not in the branch (absent from `BRANCH_SUMMARY:13-79`), so not a leak today, but do not paste the header or Section 6 into the PR, and reword `:163`'s "second reviewer's corrections"; note that public commit `7f30d25`/`bedf775` subjects carry "(review pending)" (`BRANCH_SUMMARY:3,5`).

Scope limits: `docs/iii21-anatomy.md` (linked at `README.md:74`) and `known_answer.py`/`iii21_facts.py` are not in the snapshot, so I could not confirm they contain no stale `P~F` reference; the R1 commit message claims only `plan.py` and `test_route_lineage.py` were touched for portability, which makes a leftover reference unlikely but unproven.

COUNTS: P0=0 | P1=0 | P2=7
VERDICT: CLEAR_FOR_PUBLIC_PR

session_id: local-84c50ac6dc0cbb26ed6c2491e6f062af316333d02e58baedd832bcb1c9c15ea5
`````

---

## Panel B (`vibe` / `mistral-large-4-0`) Verbatim Output

`````markdown
All 9 files read. Here is the adversarial audit.

## P1-1 Closure — `experiments/cold_start_macro/plan.py`

- Docstring (`plan.py:1-3`) no longer mentions `'P~F'`; matches the supported directives documented in `README.md:84-91` (`F: RRRD`, `P>14,3`). The R2 diff (`DELTA_R1_TO_R2.patch`) removes exactly that phrase.
- `Plan.run()` (`plan.py:67-83`) fail-closed trace:
  - `'Z: R'`, `'Q>1,2'` → `h not in ACT` guard at `plan.py:72-73` raises `ValueError`.
  - `'P~F'`, `'F?1'`, `'F'` → fall to the `else` at `plan.py:80-81` → `ValueError`.
  - `'F>1'`, `'F>1,2,3'` → tuple-unpack `ValueError` at `plan.py:78`; `'F>a,b'` → `int()` `ValueError`. All are `ValueError`, fail-closed.
  - `'F:'` → accepted as a no-op switch (non-blocking edge case); `'F: R X'` presses the space as a key (non-blocking; oracle treats unknown keys as no-ops). Multi-line scripts with an invalid second line raise after the first line mutated state — the error is still raised, no silent fallthrough.
- Regression test `test_rejects_unsupported_directives` (`tests/test_cold_start_plan_and_receipts.py:33-40`) covers `'P~F'`, `'F?1'`, `'F'`, `'Z: R'` and asserts `route == ""` and `log == []`.

## P1-2 Closure — `receipts_analysis.py`

- The PEP 701 nested same-quote f-string is gone; `receipts_analysis.py:26-27` precomputes `passes_summary` with a plain f-string, so line 27 stdout (`arms: N; passes: ...`) is byte-identical to R1.
- Full-file scan (`receipts_analysis.py:1-45`): no nested f-strings, no outer-quote reuse inside `{...}`, no backslashes in expressions, no `except*`, no `type X = ...`. The dict comprehension inside the f-string at line 37 uses no reused quotes. File parses on 3.10–3.14 given `pyproject.toml:10` (`requires-python = ">=3.10"`).

## Regression tests

- `tests/test_cold_start_plan_and_receipts.py` and `tests/test_route_lineage.py`: 0 bare `assert` statements; all checks are `unittest.TestCase` methods, active under `-O`.
- Both suites put `ROOT` on `sys.path` before importing `experiments.*` (`test_cold_start_plan_and_receipts.py:10-14`, `test_route_lineage.py:13-17`); the receipts test runs the script end-to-end via `sys.executable -I -B` in a temp fixture and asserts exact stdout (`test_cold_start_plan_and_receipts.py:139-141`).
- AST PEP-701 check (`test_no_pep701_fstring_syntax`, lines 46-64): sound for the target file. Minor conservatism: it flags any nested `JoinedStr` even when the inner f-string uses different quotes (legal pre-3.12) — a false-positive-prone but fail-safe posture, non-blocking.

## Hygiene

- `DELTA_R1_TO_R2.patch` and `BRANCH_SUMMARY.txt`: no host paths, secrets, or tracking IDs in the R2 delta (commit author email is normal git metadata).
- `SOKO_PR_PACKAGE.md` PR 3 title/body (Section 4, lines 133-174): no host paths or secrets; body correctly describes the R1 portability fix.
- Stale metadata: `SOKO_PR_PACKAGE.md:17` and the Section 4 header (line 133) still cite tip `7f30d25b`, `66` files, and a verification receipt that omits the new `tests/test_cold_start_plan_and_receipts.py`; R2 tip is `c7f972ed` with `67` files (`BRANCH_SUMMARY.txt:80`). This doc is local-only staging, not pushed, so it is a doc-sync item, not a PR defect.

## Findings

- **P0:** none.
- **P1:** none — both R1 blockers are cleanly closed with zero regressions.
- **P2:**
  1. `SOKO_PR_PACKAGE.md:17` and `:133-174` carry stale R1 metadata (`7f30d25b`, `66` files, missing the new 143-line test suite); refresh to `c7f972ed` / `67` files before creating the PR.
  2. `plan.py:75-77` accepts `'F:'` as a silent no-op and `'F: R X'` presses a literal space; fail-closed on errors, but worth a docstring note.

COUNTS: P0=0 | P1=0 | P2=2
VERDICT: CLEAR_FOR_PUBLIC_PR
`````
