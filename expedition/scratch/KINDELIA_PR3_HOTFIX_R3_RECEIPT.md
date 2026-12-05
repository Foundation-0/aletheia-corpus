# Kindelia PR3 R3 Surgical Citation & README Hotfix Receipt (`$0.00`)

- **Date:** `2026-12-05 UTC`
- **Role:** `kindelia-pr3-r3`
- **Work Clone:** `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` (returned cleanly to `main`; `git status --ignored --short` empty; `.lake/` removed; `0` upstream Kindelia files in `$HOME/Projects/expedition/`)
- **Source Fork:** `ahrazzle/Kindelia` (`0` upstream PR opened for PR3; live PR1 `#332` and live PR2 `#333` completely untouched)
- **Updated PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 740f5a892fa1ee0ff093d917d6404c9cd492404ae016517a6a4d5624d47dcbca`)

---

## Fork Branch SHAs (`git ls-remote origin` Verified)

| PR | Branch (`ahrazzle/Kindelia`) | Previous R2 SHA | New R3 SHA | Diff Stat vs `main` | Upstream `main` (`034f4b09`) Merge |
|---|---|---|---|---|---|
| **PR 1** | `fix/diff-at-overflow-and-type-root-oob` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` (untouched, live `#332`) | — | untouched |
| **PR 2** | `fix/net-recv-part-spoof-kind` | `a58263c9d847468ebe016ec39ef71701defb5f1c` | `a58263c9d847468ebe016ec39ef71701defb5f1c` (untouched, live `#333`) | — | untouched |
| **PR 3** | `feat/lean4-consensus-laws` | `1a324f581c58188198ed44e9112341e80ddb3e73` | **`7aa69e715aef197360d802149cc508e0319f3ceb`** | `13 files (+2721)` | **`CLEAN_MERGE=1`** |

---

## R2 Audit Finding Closure Table (PR 3: `2/2 P1` + `10/10 P2` Closed)

### Blocking `P1` Findings (`2/2` Closed)

| Finding | Resolution |
|---|---|
| **`P1-1`** (`DiffAt.lean:6,16-18,43-44,383,397,406,419`, `lean/README.md:11`, `KINDELIA_PR_DRAFTS.md:91`, PR3 commit msg — citing unmerged `#332` formula as current `clang/block.c:89-103` and calling `main` `"pre-fix"`) | Removed all `"pre-fix"` wording (`0` hits). Split citations accurately against current `main` (`9ea000c4`): `diffQ` proves exact parity with `bend/block.bend:106-112` `Diff.at.q` (`diff_at_matches_bend_q`) and matches the unsigned-shift C replacement proposed in `#332`; `diffWork` matches `clang/block.c:97-103` and `bend/block.bend:129-154`; `oldCWrappedQ`/`oldCWrappedMant` model the signed `int64_t` `diff_at` currently on `main` (`clang/block.c:89-94`, `9ea000c4`) under `-O2` wraparound. |
| **`P1-2`** (`lean/README.md:3`, `KINDELIA_PR_DRAFTS.md:85` — single-typechecker rationale misattributed to `PAPER.md`) | Removed the misattributed single-typechecker rationale (`0` hits). Stated accurately what `PAPER.md` §1.4 (`117-121`) and §5 (`483-485`) actually say: `PAPER.md` (§1.4, §5) plans formal consensus proofs in Lean alongside Bend and lists them as not yet built. |

### Non-Blocking `P2` Cleanups (`10/10` Closed, Zero Proof Regressions)

| # | Finding | Resolution |
|---|---|---|
| **P2-1** | `StackBound.lean:8-10` omitted `(measured with no call inlined, 5.33 to 15.56 a work; not proved)` from verbatim `SPEC.md:854-857` quote | Restored the full parenthetical verbatim and explicitly documented in `StackBound.lean` header, `lean/README.md`, and PR3 draft that the `16`/`72` rates are assumed hypotheses (`LinearBounded`). |
| **P2-2** | `StackBound.lean:31-32` unused `FILE_BYTES_MAX := 2 ^ 16` contradicted strict `< 2^16` docstring | Deleted the dead unused definition (`0` references; zero proof impact). |
| **P2-3** | `StackBound.lean:34-37`, `lean/README.md`, PR3 draft attributed `2^22` directly to `SPEC.md §13 Gap 26` | Clarified `BLOCK_FILE_BYTES_MAX = 2^22` (`4,194,304`) is *derived* from `SPEC.md §2` (`2^28 / 2^6`), and explicitly disclosed `SPEC.md §13 Gap 26` (`SPEC.md:987-994`, machine-code memory ceiling `2^31 - 2^27` bytes) as separate, open, and unmodeled. |
| **P2-4** | `TxCoinFork.lean` `Nat` vs `u64` and depth-1 `USER` sender assumption vs `clang/exec.c:240-246` | Documented both scope boundaries in `TxCoinFork.lean` header / `stepSend` docstring, `lean/README.md`, and PR3 draft (`bend/LAWS.bend` `tx_coin` mod `2^64` vs unbounded `Nat` with `RewardSupply` unlinked; depth-1 `Entry.account` assumption reachable only via SHA3 preimage `Inst` at `tx->from`). |
| **P2-5** | `TxCoinFork.lean:875-878` `word.U128.add` wrapping citation & single-step scope | Cited `bend/word.bend:487-492` (`U128.add`, wrapping mod `2^128`) alongside `clang/chain.c:450` and `bend/chain.bend:1225`, and stated Part 2 models single-step wrapping addition only (`l.work > best.work` selection, tie-breaking, and chain-level folds not modeled). |
| **P2-6** | `DiffAt.lean:114` possessive `"our"` | Removed `"our"` (`0` `"our"`/`"we"` hits across PR3 files, commit msg, and PR3 draft). |
| **P2-7** | `lean/README.md:11` omitted `level < 2^32` hypothesis on `diff_expo_no_i64_overflow` | Explicitly stated `level < 2^32` (matching C `u32 LEVEL` at `clang/tx.c:70`; `SPEC.md §2` / `bend/block.bend:117` use `U64`) in `DiffAt.lean`, `lean/README.md`, PR3 draft, and commit msg. |
| **P2-8** | `SignGuard` stops at per-chain tops without modeling final `H(tops)` key hash | Added explicit scope boundary in `SignGuard.lean`, `lean/README.md`, and PR3 draft noting `sign_opens_all_chains` stops at `signTopVec` and the final `H(tops)` key hash (`bend/LAWS.bend:58-62`) follows by congruence. |
| **P2-9** | `Basic.lean` `Nat.div`/`Nat.mod` helpers rely on pinned Lean `4.36.0` `Init` internals | Noted `Nat.div.go.eq_def`, `Nat.modCore.go.eq_def`, and `Nat.div_rec_fuel_lemma` toolchain pin dependency in `Basic.lean`, `lean/README.md`, PR3 draft, and commit msg. |
| **P2-10** | Headline-law vs helper-count framing and repeated 5-axiom list (`H4`) | Reordered `lean/README.md`, PR3 draft, and commit msg to lead with the 5 consensus-law modules (69 declarations) backed by 50 `Basic` helpers (119 total declarations audited 1:1), and stated the 5-axiom list once per document. |

---

## Independent Deterministic Verification Verdicts (`$0.00`)

- **Lean `4.36.0` Build & Manifest (Pure-`Init`):**
  - `lake clean && lake build`: **`Build completed successfully (19 jobs)`**, **`0` warnings**.
  - `lake-manifest.json`: `"packages": []`.
- **Public-Theorem Completeness & Zero-Axiom Bijection (`lake env lean VerifyAxioms.lean`):**
  - **`EXACT_BIJECTION_ZERO_AXIOMS=PASS 119/119`** (`Basic` 50, `SignGuard` 8, `DiffAt` 11, `RewardSupply` 10, `TxCoinFork` 32, `StackBound` 8; `missing=0`, `extra=0`, `dups=0`, `non_clean=0`, `out_mismatch=0` — every public theorem prints `does not depend on any axioms`).
- **Independent Kernel Replay (`lake env leanchecker --fresh`):**
  - **`8/8 RC=0`** across `KindeliaLaws.Basic`, `KindeliaLaws.SignGuard`, `KindeliaLaws.DiffAt`, `KindeliaLaws.RewardSupply`, `KindeliaLaws.TxCoinFork`, `KindeliaLaws.StackBound`, `KindeliaLaws`, and `VerifyAxioms`.
- **Hygiene, Safety, `apros`, & Containment Checks:**
  - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import KindeliaLaws` on `lean/`: **`PASS`** (`files=13`, `lean_files=8`, `lean_findings=0`, `lean_notices=0`, `leaks=0`, `safety_findings=0`, `path_findings=0`, `crlf=0`, `pycache=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene` on `KINDELIA_PR_DRAFTS.md`: **`PASS`** (`files=1`, `leaks=0`, `safety_findings=0`, `path_findings=0`, `crlf=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene` on exported `pr3.diff`: **`PASS`** (`leaks=0`, `safety_findings=0`, `path_findings=0`).
  - Forbidden-token regex scan across all 13 `lean/` files, PR3 commit message, `pr3.diff`, and PR3 draft section: **`TOTAL_FORBIDDEN_HITS=0`** (`0` `"pre-fix"`, `0` `"single typechecker"`/`"single checker"`, `0` `FILE_BYTES_MAX`, `0` `"our"`/`"we"`, `0` `"literally"`, `0` `satAdd128`/`saturat`, `0` host paths, `0` internal IDs, `0` SPDX/copyright/legal headers).
  - `apros` (`SOP-24`) applied to `lean/README.md` and PR3 section of `KINDELIA_PR_DRAFTS.md` (proposition-first, accurate technical distinctions, concise, zero hype/preamble).
  - Containment: `0` upstream Kindelia files in `$HOME/Projects/expedition/`; `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` clean on `main` (`git status --ignored --short` empty).
