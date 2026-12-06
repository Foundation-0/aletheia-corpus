# Blinded Multi-Arch Tier-P1 R2 Pre-Push Audit (`SOP-11` / `H4`): `ahrazzle/soko` PR 3 (`pr/rescue-confident-euler @ c7f972ed`)

- **Audit ID:** `AUDIT-SOKO-PR3-R2`
- **Date (UTC):** `2026-12-05T21:25Z`
- **Directive:** `council-soko-pr3-r2` (`#6860`) per `SOP-11` / `SOP-24` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 (`0` Claude models, `$0.00` push — `origin/pr/rescue-confident-euler` absent, `0` GitHub PRs/comments posted, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/soko_pr3_r2_audit/` cleaned post-verdict `SNAP_GONE=1`).
- **Target Audited (`$HOME/Projects/expedition/worktrees/soko-pr-prep`):**
  - **Branch:** `pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` (remediated from R1 tip `7f30d25b980356d57606c5e2551e18ed5a69d6d0`; `main @ 0e3b454d641984372c70e7f7704c31421a92002d` untouched; `DIRTY=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`).
  - **Branch Scope vs `main`:** `67` files (`+18,967 / -0`), `9` linear commits ahead of `main` (`0/67` files overlapping `main`).
  - **R1 -> R2 Delta (`7f30d25b..c7f972ed`, `3` files, `+150 / -2`):**
    1. `experiments/cold_start_macro/plan.py` (`90` L, `3,906 B`, `sha256:7c9d6f659ec6991897f4fb8e49cb11afe159e6a7422f8101da9b56495a19204b`)
    2. `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py` (`45` L, `2,541 B`, `sha256:4c1d706a82cac5ea96772ff2aecbde7fb2414cfab635bb4e0cfbd9567f24c203`)
    3. `tests/test_cold_start_plan_and_receipts.py` (`143` L, `5,815 B`, `sha256:ddfc9baa0a3374f9ecada883ca9c9f242022c46395078d4d4f2fd9c5781f14d6`)
  - **Companion Context Audited:** `tests/test_route_lineage.py` (`99` L, `4,300 B`, `sha256:5fed01e095d2f00348295be0cc4831e7c4fb04d7484b2405a7120d5e8ab90735`), `experiments/cold_start_macro/README.md` (`97` L), `pyproject.toml` (`25` L), and `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` (`255` L, `26,737 B`, `sha256:bfaa5cf67c5afb37e77dc1f9dfd5aaaa2bf929125bc51b5e2f2bdfde1c003696`).

---

## 1. Final Verdict & Severity Matrix (`P0 | P1 | P2`)

| Reviewer / Stage | Raw `P0 \| P1 \| P2` | Verdict | Notes |
|---|---:|---|---|
| **Panel A** (`hermes` / `deepseek/deepseek-v4.1-flash-1017`) | `0 \| 0 \| 7` | **`CLEAR_FOR_PUBLIC_PR`** | `111.8s`, `rc=0`, `log=8,741 B` (`83dfd50f...`), `homing=ORBITING p_fail=0.29 score=+0.42` |
| **Panel B** (`vibe` / `mistral-large-4-0`) | `0 \| 0 \| 2` | **`CLEAR_FOR_PUBLIC_PR`** | `33.6s`, `rc=0`, `2` turns, `9` RO `file_system.read_file` effects (`0` writes/bash), `extracted=3,730 B` (`27fd54a5...`), `homing=CONVERGING p_fail=0.14 score=+0.72` |
| **Host-Adjudicated Verdict** | **`0 \| 0 \| 7`** | **`CLEAR_FOR_PUBLIC_PR`** | Both R1 `P1` blockers (`plan.py` `P~F`/unknown-op silent fallthrough & `receipts_analysis.py:26` Py3.10 PEP-701 f-string) verified `CLOSED` with `0` regressions, `0` leaks, `0` bare `assert`s, and `0` merge conflicts vs `main`, PR `#80`, and PR `#81`. |

**Summary Decision:** **`pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` is `CLEAR_FOR_PUBLIC_PR` (`P0: 0 | P1: 0 | P2: 7`).** When creating the GitHub PR body (`pr3_body.md`) and updating `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md`, refresh §1 (`L17`) and §4 (`L133-174`) from `7f30d25b` / `66` files / `+18,819` to `c7f972ed` / `67` files / `+18,967` and list `tests/test_cold_start_plan_and_receipts.py` (`5/5 x 3`) alongside `tests/test_route_lineage.py` (`8/8 x 3`).

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/soko_pr3_r2_audit/r2/PROMPT_BLIND.md` (`4,249 B`, `sha256:631980814a07ee58eeb0bff0ddcceaf2b3b2a265519cba51d93b6517dd40d18f`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`, `0` model/vendor/tier/CLI/host-path/tracking tokens).
- **Snapshot Isolation:** Read-only (`0444`/`0555`) tree at `$HOME/.cache/aletheia-snaps/soko_pr3_r2_audit/r2/snap/` containing `9` files (`1,037` lines total): `DELTA_R1_TO_R2.patch` (`203` L), `BRANCH_SUMMARY.txt` (`80` L), `experiments/cold_start_macro/plan.py` (`90` L), `experiments/cold_start_macro/README.md` (`97` L), `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py` (`45` L), `tests/test_cold_start_plan_and_receipts.py` (`143` L), `tests/test_route_lineage.py` (`99` L), `pyproject.toml` (`25` L), and `SOKO_PR_PACKAGE.md` (`255` L); `aletheia audit-check --safety-scan --include-host-hygiene PASS` (`9/9`).
- **Critiques Archive:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SOKO_PR3_R2_CRITIQUES.md` (`18,004 B`, `sha256:858e7e40e7f81542e8574d7234f6db17ccc2d5e5d882bf147dd37f6fed1ed38f`, `aletheia audit-check PASS`).
- **Host Adjudication of Panel Claims:**
  - **Refuted Panel B (`vibe`) claim on `oracle.step()`:** Panel B claimed `'F: R X'` presses space as a key and `"oracle treats unknown keys as no-ops"`. Host inspection of `soko_mcp/oracle.py:458-459` (`if key not in ("U", "D", "L", "R", "A"): raise ValueError(...)`) and live execution `Plan().run("F: R X")` refute this: `' '` raises `ValueError: Invalid key ' '; expected U, D, L, R, or A` (consolidated under `P2-3` via Panel A's accurate observation that `plan.py:77` delegates character validation to `oracle.step()`).
  - **Closed Panel A (`hermes`) Scope Limits on Host:** Panel A could not check un-snapshotted `docs/iii21-anatomy.md`, `known_answer.py`, `iii21_facts.py`, or `soko_mcp/oracle.py`, nor execute the suites. Host search across all `67` files in `main..c7f972ed` confirmed `0` stale `P~F`/`~F` references outside `tests/test_cold_start_plan_and_receipts.py:21,30`, and host runs executed all suites directly on both Python `3.14.8` and `3.12.16`.

---

## 3. Host Deterministic Verification Matrix (`$0.00`, Isolated Temp Exports)

| Check | Scope / Environment | Observed Result |
|---|---|---|
| **R1 `P1-1` Closure (`plan.py`)** | `experiments/cold_start_macro/plan.py:1-3, 67-83` + `soko_mcp/oracle.py:458-459` + repo-wide `P~F` scan | **CLOSED** — `'P~F'` removed from docstring (`:1-3`), matching `README.md:84-91`; `0` other `P~F`/`~F` occurrences across all `67` PR 3 files outside `test_cold_start_plan_and_receipts.py:21,30`. `Plan.run()` fails closed with `ValueError` across `11/11` invalid inputs tested live (`'P~F'`, `'P~F # comment'`, `'F?1'`, `'F'`, `'Z: R'`, `'Q>1,2'`, `'F>1'`, `'F>1,2,3'`, `'F>a,b'`, `'F=R'`, `'F~1,2'`) plus `'F: R X'` (`oracle.py:458-459`). Empty/comment scripts yield `route=''`, `log=[]`; valid `Plan().run("F: R\nF>2,1")` yields `active=('F', (2, 1))`, `route='RL'`, `log=[('F: R', 'R'), ('F>2,1', 'L')]`. |
| **R1 `P1-2` Closure (`receipts_analysis.py`) & Py3.10+ AST** | `ast.parse(..., feature_version=(3, 10))` + explicit PEP-701/3.11+ AST scan across all `11` `.py` files in PR 3 | **CLOSED** — `receipts_analysis.py:26-27` binds `passes_summary = ", ".join(f"{a} {h['total_passed']}/{h['total_count']}" for a, h in arms.items())` outside `print(f"arms: {len(arms)}; passes: {passes_summary}")`. All `11/11` `.py` files pass `ast.parse(..., feature_version=(3, 10))` with `0` bare `assert`s. Because `ast.parse(..., feature_version=(3, 10))` on Py `3.14` does not reject R1's PEP-701 f-string (`7f30d25b:26`), an explicit `JoinedStr` / outer-quote-reuse / backslash / `TryStar` (`3.11+`) / `TypeAlias` (`3.12+`) AST scanner verified `0` PEP-701 or `>=3.11` constructs in `receipts_analysis.py` (while rejecting `7f30d25b:26` with 3 findings); note only Py `3.12.16` and Py `3.14.8` are installed locally (`3.10`/`3.11` absent). |
| **New & Existing PR 3 Suites (`3x -I`)** | Both `/usr/bin/python3` (`3.14.8`, no `numpy`) and venv Py `3.12.16` (`numpy`, `CUDA_VISIBLE_DEVICES=""`) | **PASS (`13/13` runs OK)** — `tests/test_cold_start_plan_and_receipts.py`: **`5/5 OK x 7`** (`-I -B`, `-I -O -B`, `-I -B -W error` on Py `3.14.8` and Py `3.12.16`, plus `-I -OO -B` on Py `3.14.8`, verifying stdout `"arms: 3; passes: B0 0/2, B1 1/2, P2-B 2/2"` and `0` bare `assert`s); `tests/test_route_lineage.py`: **`8/8 OK x 6`** (`-I -B`, `-I -O -B`, `-I -B -W error` on both interpreters). |
| **Merge Matrix (`main`, PR `#80`, PR `#81`)** | `git merge-tree --write-tree` + temp 3-way octopus merge (`e27a5101` + `5f730cb9` + `c7f972ed` on `0e3b454d`) | **PASS** — `0` conflicts against `main` (`48f3c6c6...`), PR `#80` (`6cf9a887...`), and PR `#81` (`c6c61451...`); 3-way octopus merge clean (`rc=0`), `soko_mcp.integrity` `21/21` (`39eed1a3...`), and `10` core+PR1+PR3 suites pass **`82/82 OK x 6`** (`0` skips across `-I -B`, `-I -O -B`, `-I -B -W error` on both Py `3.14.8` and Py `3.12.16`, `36.27s–54.90s`; an earlier 11-suite run adding `test_mde_soko` hit 1 failure under parallel load in `-W error`/`-B`/`-O -B` consistent with R1's 4.0s `SOKO-VAL-15` cell timeout, and direct `-I` on `test_mde_soko` requires `PYTHONPATH=.`). |
| **Clean `git archive` Build & Script Check** | `experiments/cold_start_macro/{strat.cpp,iii21_facts.py}` | **PASS** — `g++ -O2 -std=c++20 -Wall -Wextra strat.cpp` compiles (`rc=0`, `8` stderr warning lines); `iii21_facts.py` under `-I -B` exits `rc=0` (`9` lines). |
| **Hygiene, Leaks & `audit-check`** | All `67` PR 3 files (`main..c7f972ed`) + `SOKO_PR_PACKAGE.md` §1/§4 + worktree | **PASS** — `0` personal/workstation home-directory paths, `$HOME`, secrets, `SOP-*`/`CS-*`/`EXP-*`/`AUDIT-*`/`Track *`/`#6xxx`, binaries, or CRLF across all `67` files and `SOKO_PR_PACKAGE.md` §1/§4 (`L17, L133-174`). `aletheia audit-check --safety-scan --include-host-hygiene PASS` on all `8/8` PR 3 top-level paths, `SOKO_PR_PACKAGE.md`, `pr3_only_excerpt.md`, `PROMPT_BLIND.md`, `snap/`, and `BLIND_AUDIT_SOKO_PR3_R2_CRITIQUES.md`. Worktree `soko-pr-prep` clean (`dirty=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`). |

---

## 4. Adjudicated Itemized Findings (`P0: 0 | P1: 0 | P2: 7`)

- **P0 Blockers:** None.
- **P1 Blockers:** None (`plan.py` silent `P~F`/unknown-op fallthrough and `receipts_analysis.py:26` Python `3.10`/`3.11` PEP-701 f-string `SyntaxError` are both verified `CLOSED`).
- **P2 Non-Blocking Polish / Doc-Sync Items (`7`):**
  1. **`P2-1` (`SOKO_PR_PACKAGE.md:17,133,137,141,144-148,159,161,164`, `hermes P2-1` + `vibe P2-1`):** Local staging package §1 and §4 still carry R1 metadata (`7f30d25b`, `66` files, `+18,819 / -0`, omitting `c7f972ed`, `67` files, `+18,967 / -0`, and `tests/test_cold_start_plan_and_receipts.py`). Refresh when generating `pr3_body.md` before `gh pr create`.
  2. **`P2-2` (`experiments/cold_start_macro/plan.py:75-77`, `hermes P2-2` + `vibe P2-2`):** `'F:'` / `'F: '` executes `self.switch(h)` with zero keys and appends `('F:', '')` (live-verified). Benign switch-only behavior; optionally require `len(rest[1:].strip()) >= 1` if empty colon lines should raise.
  3. **`P2-3` (`experiments/cold_start_macro/plan.py:77`, `hermes P2-5`, `vibe P2-2` refuted):** `Plan.run()` delegates key-character validation to `soko_mcp/oracle.py:458-459`, which raises `ValueError: Invalid key ' '; expected U, D, L, R, or A` on `'F: R X'` (failing closed after pressing `'R'`, not a silent no-op as `vibe` thought); optionally pre-validate `set(keys) <= {'U','D','L','R','A'}` in `plan.py`.
  4. **`P2-4` (`experiments/cold_start_macro/plan.py:79` & `tests/test_cold_start_plan_and_receipts.py:29-36`, `hermes P2-3`):** Malformed arrow coordinates (`'F>1'`, `'F>1,2,3'`, `'F>a,b'`) raise Python unpack/`int` `ValueError` rather than a directive-formatted error, and are not explicitly included in `test_rejects_unsupported_directives`.
  5. **`P2-5` (`experiments/cold_start_macro/plan.py:67-83`, `hermes P2-4`):** `Plan.run()` mutates `self.o`, `self.route`, and `self.log` incrementally per line; `"F: R\nP~F"` leaves `route='R', log=[('F: R', 'R')]` before raising `ValueError`.
  6. **`P2-6` (`tests/test_cold_start_plan_and_receipts.py:20-21,44-63`, `hermes P2-6` + `vibe` note):** `test_no_pep701_fstring_syntax` flags any nested `JoinedStr` (including legal pre-3.12 `f"{f'{1}'}"`) and slices `[:1]` on triple-quoted f-strings (live-reproduced); `test_docstring_omits_unsupported_tilde` becomes vacuous under `-OO`; and local host lacks native Py `3.10`/`3.11` interpreters.
  7. **`P2-7` (`SOKO_PR_PACKAGE.md:6,163,238,240,243`, `hermes P2-7`):** Staging doc header/footer contain local `$HOME/...` paths and internal workflow text outside §4's Ready-to-Post PR body (do not copy §6 verbatim), and `:163` mentions `"Includes the second reviewer's corrections"` (matching public commit `7c59c5c`).

---

## 5. Ship Gate

- **`pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` is `CLEAR_FOR_PUBLIC_PR` (`0 P0 | 0 P1 | 7 P2`).**
- When opening PR 3, generate an updated `pr3_body.md` citing `c7f972ed` (`67` files, `+18,967 / -0`) and `tests/test_cold_start_plan_and_receipts.py` (`5/5` x `3x -I`) + `tests/test_route_lineage.py` (`8/8` x `3x -I`), verify `aletheia audit-check --safety-scan --include-host-hygiene` on `pr3_body.md`, and push `pr/rescue-confident-euler`.
