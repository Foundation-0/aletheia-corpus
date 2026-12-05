# Kindelia PR3 R4 Final Citation & Rebase Polish Receipt (`$0.00`)

- **Date:** `2026-12-05 UTC`
- **Role:** `kindelia-pr3-r4`
- **Upstream `kindelia/Kindelia:main` HEAD (verified live):** `034f4b09d10f764bd90608b45c1321d81d2efbff`
- **Work Clone:** `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` (returned cleanly to `main`; `git status --ignored --short` empty; `.lake/` removed; `0` upstream Kindelia files in `$HOME/Projects/expedition/`)
- **Source Fork:** `ahrazzle/Kindelia` (`0` upstream PR opened for PR3; live PR1 `#332` and live PR2 `#333` completely untouched)
- **Updated PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 95be4ff416a91aac7be692c542283ce88502fee5ed0537d2de73b6d6eb8c551b`)

---

## Fork Branch SHAs (`git ls-remote origin` Verified)

| PR | Branch (`ahrazzle/Kindelia`) | Previous R3 SHA | New R4 SHA | Diff Stat vs `upstream/main` (`034f4b09`) | Merge Check |
|---|---|---|---|---|---|
| **PR 1** | `fix/diff-at-overflow-and-type-root-oob` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` (untouched, live `#332`) | — | untouched |
| **PR 2** | `fix/net-recv-part-spoof-kind` | `a58263c9d847468ebe016ec39ef71701defb5f1c` | `a58263c9d847468ebe016ec39ef71701defb5f1c` (untouched, live `#333`) | — | untouched |
| **PR 3** | `feat/lean4-consensus-laws` | `7aa69e715aef197360d802149cc508e0319f3ceb` | **`34756b6190cb26a36f7a24115b85549b5102f7af`** | `13 files (+2733)` | **`CLEAN_MERGE=1`** |

---

## R3 Audit Finding Closure Table (PR 3: `3/3 P1` + `13/13` Actionable `P2` Closed; `P2-14` Auto-Link/Identity N/A)

### Blocking `P1` Findings (`3/3` Closed)

| Finding | Resolution |
|---|---|
| **`P1-1`** (`"119 public declarations"` factually false vs `119` public theorems + `70` non-theorem decls) | Replaced every `"public declarations"` / `"declarations"` with `"public theorems"` / `"theorems"` across `lean/README.md`, `lean/VerifyAxioms.lean:5-6`, `KINDELIA_PR_DRAFTS.md` PR3 section, and the PR3 commit message (`69` public theorems in 5 consensus-law modules + `50` `Init` helper theorems in `Basic.lean` = `119` public theorems audited 1:1; `0` `"declaration"` hits remaining). |
| **`P1-2`** (Stale `"current main (9ea000c4)"` vs upstream `main` HEAD `034f4b09`) | Rebased `feat/lean4-consensus-laws` cleanly onto `upstream/main` (`034f4b09d10f764bd90608b45c1321d81d2efbff`), verified every cited `file:line` via `nl -ba` against `034f4b09`, and updated all `9ea000c4` -> `034f4b09` across `DiffAt.lean`, `lean/README.md`, `KINDELIA_PR_DRAFTS.md`, and the PR3 commit message (`0` `9ea000c4` hits remaining). |
| **`P1-3`** (`TxCoinFork.lean:773` cited `clang/exec.c:341` for `e->depth == 1`) | Verified via `nl -ba clang/exec.c` that line `335` is `if (e->depth == 1) {` (`341` is `e->depth--;`); updated `TxCoinFork.lean` to exact `clang/exec.c:335`. |

### Non-Blocking `P2` Line-Number & Wording Closures (`13/13` Actionable Closed + 3 Additional `exec.c` Range Tightens)

| # | Finding | Resolution (`nl -ba` Verified on `034f4b09`) |
|---|---|---|
| **P2-1** | `bend/block.bend:117` is pattern match; `level: word.U64` is at `bend/tx.bend:43-44` | Updated `DiffAt.lean`, `lean/README.md`, `KINDELIA_PR_DRAFTS.md`, and commit message to cite `SPEC.md §2` (`SPEC.md:75`) and `bend/tx.bend:43-44`. |
| **P2-2** | Quoted `U128.add` comment is on `bend/word.bend:486` | Widened `bend/word.bend:487-492` -> `bend/word.bend:486-492` across `TxCoinFork.lean`, `lean/README.md`, `KINDELIA_PR_DRAFTS.md`, and commit message. |
| **P2-3** | `bend/LAWS.bend:225-227` `reward_sum` proves `< 2^64`; `< 2^53` comes from `SPEC.md:560-561` & `RewardSupply` | Clarified `bend/LAWS.bend:478-479, 503-537` (`reward_sum < 2^64` at `bend/LAWS.bend:225-227`, tightened to `< 2^53` in `SPEC.md:560-561` and `RewardSupply`) in `TxCoinFork.lean`, `lean/README.md`, and `KINDELIA_PR_DRAFTS.md`. |
| **P2-4** | Cite `clang/sign.c:62-69` (`sign_key`) / `SPEC.md §4` alongside `bend/LAWS.bend:58-62` (`sign_opens`) | Added `clang/sign.c:62-69` `sign_key` and `SPEC.md §4` alongside `bend/LAWS.bend:58-62` `sign_opens` in `SignGuard.lean`, `lean/README.md`, `KINDELIA_PR_DRAFTS.md`, and commit message. |
| **P2-5** | `lean/README.md:5`: 4 modules match `bend/LAWS.bend`, `StackBound.lean` formalizes `SPEC.md §2`/`§13 Gap 2` | Updated `lean/README.md:5`, `KINDELIA_PR_DRAFTS.md:85`, and commit message cleanly. |
| **P2-6** | Align `SPEC.md §7–§8` (Part 1 `tx_coin`) vs `§9`, `§13 Gap 15` (Part 2 fork work) | Split cleanly in `lean/README.md:12`, `KINDELIA_PR_DRAFTS.md:92`, and commit message. |
| **P2-7** | Narrow `Done` return citation `clang/exec.c:340-346` -> `340-342` (plus exact `exec.c` bounds) | Tightened `TxCoinFork.lean` `stepRet` to `clang/exec.c:340-342`, `exec_inst` to `193-226`, `exec_loop` to `316-348`, `BodyStep` to `171-348`, and top-level `exec.c` range to `171-449` (including `exec_defn` at `171`). |
| **P2-8** | `SPEC.md §5` defines only `Account`/`Contract`; runtime `Busy` is in `clang/state.c:198-207` / `bend/state.bend:10, 38-41` | Added `clang/state.c:198-207` and `bend/state.bend:10, 38-41` for runtime `Busy` in `TxCoinFork.lean`, `lean/README.md`, `KINDELIA_PR_DRAFTS.md`, and commit message. |
| **P2-9** | `TxCoinFork` does not import `DiffAt` (`1 ≤ w ≤ 2^127` are explicit hypotheses) | Documented explicitly in `TxCoinFork.lean` header and theorem docstrings (citing `diff_work_ge_one` / `diff_work_bounds` in `DiffAt.lean`), `lean/README.md`, and `KINDELIA_PR_DRAFTS.md`. |
| **P2-10** | `StackBound.lean:113-115` docstring vs `nanobend_stack_linear_bound` conclusion (`peak ≤ ...`, `depth ≤ peak` via `CallTrace.depth_le_peak`) | Clarified `StackBound.lean` docstring to state `peak ≤ 16 * work + 72 * fileBytes` (and therefore `depth ≤ peak ≤ ...` via `CallTrace.depth_le_peak`). |
| **P2-11** | `Basic.lean:93` `"Works in O(1) via GMP bignum rfl"` | Replaced with `"Reduces directly via GMP bignum rfl"`. |
| **P2-12** | `KINDELIA_PR_DRAFTS.md:90, 91, 117` wording (`report []`, `bit-exact parity`, `monotonicity ...`) | Updated to `"print does not depend on any axioms"`, `"exact model parity"`, and `"monotonicity across all eras and constancy for all eras ≥ 24"` (aligned across `lean/README.md` and commit message). |
| **P2-13** | `DiffAt.lean` `diff_at_counterexample_exact` reachability caveat (`SPEC.md:549-550`) | Added concise caveat noting `-O2` wraparound UB modeling without claiming mainnet exploitability (blocks over 8 s ahead wait under `SPEC.md:549-550`) in `DiffAt.lean`, `lean/README.md`, and `KINDELIA_PR_DRAFTS.md`. |

---

## Independent Deterministic Verification Verdicts (`$0.00`)

- **Zero Proof / Code Regressions vs R3 (`7aa69e71`):**
  - Comment-stripped diff across all 8 `.lean` files: **`LEAN_CODE_NONCOMMENT_DIFFS=0`** (0 theorem/definition/proof lines touched).
- **Lean `4.36.0` Build & Manifest (Pure-`Init`):**
  - `lake clean && lake build`: **`Build completed successfully (19 jobs)`**, **`0` warnings**.
  - `lean-toolchain`: `leanprover/lean4:v4.36.0`; `lake-manifest.json`: `"packages": []`.
- **Public-Theorem Completeness & Zero-Axiom Bijection (`lake env lean VerifyAxioms.lean`):**
  - **`EXACT_BIJECTION_ZERO_AXIOMS=PASS 119/119`** (`Basic` 50, `SignGuard` 8, `DiffAt` 11, `RewardSupply` 10, `TxCoinFork` 32, `StackBound` 8; `missing=0`, `extra=0`, `dups=0`, `non_clean=0`, `out_mismatch=0` — every public theorem prints `does not depend on any axioms`).
- **Independent Kernel Replay (`lake env leanchecker --fresh`):**
  - **`8/8 RC=0`** across `KindeliaLaws.Basic`, `KindeliaLaws.SignGuard`, `KindeliaLaws.DiffAt`, `KindeliaLaws.RewardSupply`, `KindeliaLaws.TxCoinFork`, `KindeliaLaws.StackBound`, `KindeliaLaws`, and `VerifyAxioms`.
- **Hygiene, Safety, `apros`, & Containment Checks:**
  - `audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import KindeliaLaws` on `lean/`: **`PASS`** (`files=13`, `lean_files=8`, `lean_findings=0`, `lean_notices=0`, `leaks=0`, `safety_findings=0`, `path_findings=0`, `crlf=0`, `pycache=0`).
  - `audit-check --safety-scan --include-host-hygiene` on `KINDELIA_PR_DRAFTS.md` and `pr3.diff`: **`PASS`** (`0` findings).
  - Forbidden-token & stale-citation regex scan across all 13 `lean/` files, PR3 commit message, `pr3.diff`, and PR3 draft section: **`TOTAL_FORBIDDEN_HITS=0`** (`0` `"declaration"`, `0` `9ea000c4`, `0` `exec.c:341`, `0` `O(1)`, `0` `"bit-exact"`, `0` `"report []"`, `0` `"pre-fix"`, `0` `"single typechecker"`, `0` `FILE_BYTES_MAX`, `0` `"our"`/`"we"`, `0` `"literally"`, `0` `satAdd128`/`saturat`, `0` host paths, `0` internal IDs, `0` legal/copyright headers).
  - `apros` (`SOP-24`) applied to `lean/README.md` and PR3 section of `KINDELIA_PR_DRAFTS.md` (proposition-first, direct technical register, zero hype/preamble/team pronouns).
  - Containment: `0` upstream Kindelia files in `$HOME/Projects/expedition/`; `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` clean on `main` (`WORK_CLEAN=1`, `.lake/` removed).
