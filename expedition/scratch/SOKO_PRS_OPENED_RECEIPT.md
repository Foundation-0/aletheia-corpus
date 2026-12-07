# Receipt: `ahrazzle/soko` PR Shipping & PR 3 P1 Closure (`2026-12-05`)

- **Repository:** `https://github.com/ahrazzle/soko` (`isPrivate: false`, `defaultBranchRef: main`)
- **Worktree:** `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`main` untouched at `0e3b454d641984372c70e7f7704c31421a92002d`, `dirty=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`)
- **Pre-Ship Gate:** `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PRS_R1_DEC05.md` (`sha256:1cfa135a4dcb243ea4cb8fd2160fd4a85ea7479e681010ef351c178fa428bd25`) + `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` (`sha256:bfaa5cf67c5afb37e77dc1f9dfd5aaaa2bf929125bc51b5e2f2bdfde1c003696`)

---

## 1. Live Public PRs & Review Comment Shipped

| Item | Branch / Target | Tip SHA / Target | Live URL | State | Body / Hygiene File |
|---|---|---|---|---|---|
| **PR 1 (`#80`)** | `pr/hygiene-guards-license` -> `main` | `e27a510115577e580dd778ec9598e890166e9f6d` | `https://github.com/ahrazzle/soko/pull/80` | `OPEN` (`MERGEABLE`) | `$HOME/Projects/expedition/scratch/pr1_body.md` (`audit-check PASS`) |
| **PR 2 (`#81`)** | `pr/formal-lean4-packed24-flowcut` -> `main` | `5f730cb9293b5febbd35bd29b5fb044234e1c36f` | `https://github.com/ahrazzle/soko/pull/81` | `OPEN` (`MERGEABLE`) | `$HOME/Projects/expedition/scratch/pr2_body.md` (`audit-check PASS`) |
| **PR `#64` Comment** | `PR #64` (`feat/iii20-c8-guides`) | `96736c7a8014d916c2c24696bf56bd0772c91f2c` | `https://github.com/ahrazzle/soko/pull/64#issuecomment-7445281725` | `OPEN` | `$HOME/Projects/expedition/scratch/pr64_comment.md` (`audit-check PASS`) |

- Zero PRs were merged; `main` was untouched.
- All pushed/posted titles, bodies, and comments passed `apros` + `aletheia audit-check --safety-scan --include-host-hygiene` (`0` host paths, `0` secrets, `0` internal IDs).

---

## 2. PR 3 Local P1 Fixes (`pr/rescue-confident-euler`, `0` Push)

- **Previous Tip SHA:** `7f30d25b980356d57606c5e2551e18ed5a69d6d0`
- **New Local Commit SHA:** `c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` (`67` files vs `main`, `+18,967 / -0`; `origin/pr/rescue-confident-euler` does not exist — **NOT pushed**)
- **Fixes Applied:**
  1. **`P1-1` (`experiments/cold_start_macro/plan.py`):** Removed undocumented `'P~F'` directive from module docstring (`:3`) matching `experiments/cold_start_macro/README.md`, and made `Plan.run()` fail closed with `ValueError` for unknown heroes (`h not in ACT`) or unsupported operators (`else:` branch at `:80-81`) instead of appending an empty key sequence.
  2. **`P1-2` (`evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py`):** Moved `passes_summary = ", ".join(...)` outside the outer `print(f"arms: ...")` f-string (`:26-27`), removing the PEP 701 Python `3.12+`-only nested same-quote f-string while keeping output byte-identical under `requires-python = ">=3.10"`.
  3. **Regression Tests (`tests/test_cold_start_plan_and_receipts.py`):** Added 5 `unittest` assertions (`0` bare `assert`s) covering `plan.__doc__`, valid `:` and `>` execution, `ValueError` fail-closed behavior on `P~F` / `F?1` / `F` / `Z: R`, AST pre-PEP-701 f-string validation on `receipts_analysis.py`, and isolated `subprocess` execution against temp-dir fixtures.
- **Post-Commit Verification (`c7f972ed`):**
  - `tests/test_cold_start_plan_and_receipts.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`5/5 OK x 3`**.
  - `tests/test_route_lineage.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`8/8 OK x 3`**.
  - `python3 -B -m soko_mcp.integrity`: **`21/21` verified** (`manifest_sha256: 39eed1a3f8450141265af0bfba5e04030ba160fbe031bd47253493aacc7668d1`).
  - `aletheia audit-check --safety-scan --include-host-hygiene` on `plan.py`, `receipts_analysis.py`, and `tests/test_cold_start_plan_and_receipts.py`: **`3/3 PASS`** (`0` leaks, `0` safety findings, `0` bare asserts, `0` CRLF, `0` pycache).
  - `git merge-tree --write-tree` against `main`, `pr/hygiene-guards-license`, and `pr/formal-lean4-packed24-flowcut`: **`0` conflicts**.

---

## 3. Queue Update & Next Step

- Updated `ahrazzle/soko` §1.2 rows in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.
- Next step: run R2 verification on `pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` before pushing PR 3.
