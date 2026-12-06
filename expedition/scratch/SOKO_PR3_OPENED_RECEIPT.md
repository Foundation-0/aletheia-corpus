# Receipt: `ahrazzle/soko` PR 3 (`#82`) Shipped (`2026-12-05`)

- **Repository:** `https://github.com/ahrazzle/soko` (`isPrivate: false`, `defaultBranchRef: main`)
- **Worktree:** `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`main` untouched at `0e3b454d641984372c70e7f7704c31421a92002d`, `dirty=0`, `DOT_LAKE=0`, `ELF=0`, `PR3_PYCACHE=0`; external runtime `soko_mcp/__pycache__` gitignored outside PR 3)
- **Pre-Ship Blinded Audit Gate:** `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PR3_R2_DEC05.md` (`sha256:282febb1d9b61359c6e2c07622cc9a7ecb87729978b4ef7adce6c88b6eb23d4b`, `CLEAR_FOR_PUBLIC_PR`, `P0: 0 | P1: 0 | P2: 7`)
- **Updated Package & PR Body:**
  - `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` (`sha256:0510667f88cc4171d657bc058dfe37d1f2c0f1a22b05fa2904a965475a02207d`, `audit-check --safety-scan --include-host-hygiene PASS`)
  - `$HOME/Projects/expedition/scratch/pr3_body.md` (`sha256:6c9d0638a6e88cde5b25c365f330a057548a01cc85de8de02f6a5e1a865e6d25`, `apros` pass, `audit-check --safety-scan --include-host-hygiene PASS`)

---

## 1. Live Public PR Opened

| Field | Value |
|---|---|
| **PR Number & URL** | **`#82`** — `https://github.com/ahrazzle/soko/pull/82` |
| **Title (`apros`)** | `Rescue dvn/confident-euler-k73fiz: mcproof holdout-cap check, route lineage audit, and cold-start macro search` |
| **Head -> Base** | `pr/rescue-confident-euler` -> `main` |
| **Tip SHA** | `c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` (`9` linear commits ahead of `0e3b454d`, `0` merges) |
| **Diff Scope** | `67` files added, `+18,967 / -0` (`0` conflicts vs `main`, PR `#80`, PR `#81`, PR `#79`, PR `#64`) |
| **Live GitHub State** | `OPEN` (`mergeable: MERGEABLE`) |

- Zero PRs were merged; `main` was untouched (`0` code-scanning default-setup conflict: `not-configured`).

---

## 2. Verification & Hygiene Observed

- `tests/test_cold_start_plan_and_receipts.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`5/5 OK x 3`**.
- `tests/test_route_lineage.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`8/8 OK x 3`**.
- `experiments/cold_start_macro/plan.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): `Plan().run("F: R\nF>2,1\n")` -> `('F', (2, 1))` (**`3/3 OK`**).
- `g++ -O2 -std=c++20 experiments/cold_start_macro/strat.cpp -o /tmp/soko_pr3_strat_test`: **`rc=0`** (binary removed).
- `python3 -B -m soko_mcp.integrity`: **`21/21` verified** (`manifest_sha256: 39eed1a3f8450141265af0bfba5e04030ba160fbe031bd47253493aacc7668d1`, `source_integrity_verified: true`).
- `git merge-tree --write-tree` vs `origin/main`, `origin/pr/hygiene-guards-license`, `origin/pr/formal-lean4-packed24-flowcut`, `origin/feat/gameplay-evidence-export`, and `origin/feat/iii20-c8-guides`: **`5/5 CLEAN`**.
- `aletheia audit-check --safety-scan --include-host-hygiene`: **`PASS`** across all `8/8` PR 3 top-level paths (`67` files), `pr3_body.md`, and `SOKO_PR_PACKAGE.md` (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache, `0` safety findings).

---

## 3. Queue Update

- Updated `ahrazzle/soko` §1.2 row in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`PR #82` `SUBMITTED` / `OPEN`).
