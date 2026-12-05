# Kindelia PR2 & PR3 R2 Hotfix Receipt (`$0.00`)

- **Date:** `2026-12-05 UTC`
- **Role:** `kindelia-pr23-r2`
- **Work Clone:** `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` (returned cleanly to `main`; `git status --ignored --short` empty; `0` upstream source files in `$HOME/Projects/expedition/`)
- **Source Fork:** `ahrazzle/Kindelia` (`0` upstream PRs opened for PR2/PR3; PR1 `#332` untouched at `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283`)
- **Updated PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 26d7576042d7b17a2eed671ee33c9cb24c7a14473026fe59a70fb4c33ecb9216`)

---

## Fork Branch SHAs (`git ls-remote origin` Verified)

| PR | Branch (`ahrazzle/Kindelia`) | Previous R1 SHA | New R2 SHA | Diff Stat vs `main` | Upstream `main` Merge |
|---|---|---|---|---|---|
| **PR 1** | `fix/diff-at-overflow-and-type-root-oob` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` (untouched, live `#332`) | `2 files (+7/-4)` | `CLEAN_MERGE=1` |
| **PR 2** | `fix/net-recv-part-spoof-kind` | `32a2e2a504f8f2e708b07e59b883f580f05e33f6` | `a58263c9d847468ebe016ec39ef71701defb5f1c` | `4 files (+231/-80)` | `CLEAN_MERGE=1` |
| **PR 3** | `feat/lean4-consensus-laws` | `61b4ee6d4c8007ce7383310f560823550a0bb999` | `1a324f581c58188198ed44e9112341e80ddb3e73` | `13 files (+2684)` | `CLEAN_MERGE=1` |

---

## R1 Audit Finding Closure Table

### PR 2 (`fix/net-recv-part-spoof-kind`, `0|1|4` -> `0|0|0` target)

| Finding | Resolution |
|---|---|
| **P1-1** (Overstated security framing in PR body & commit message) | Reframed PR2 commit message (`a58263c9`) and `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` accurately as a per-peer multi-packet reassembly consistency and stale-length corruption defect (`peer->parts` is per-peer for `known` peers at `clang/net.c:283-295`); zero overstated cross-peer wording. |
| **P2-1** (Test count mismatch: "7 tests" vs 6 listed) | Ran and explicitly enumerated all 7 distinct loopback UDP tests (`1..7`, adding duplicate retransmission alongside recycled-slot mismatch+recovery, fresh-slot mismatch, direct final-packet kind mismatch+recovery, out-of-order 5-packet, max `count=32`, and zero-length final on recycled slot). |
| **P2-2** (`net_whole` file attribution) | Separated `bend/LAWS.bend` (adds `law net_mismatch`; `net_whole` statement unchanged) from `bend/PROOF.bend` (updates `laws.net_whole` proof term + adds `laws.net_mismatch`) in both commit message and PR body. |
| **P2-3** (`Net.feeds` hunk note) | Noted in both commit message and PR body that `Net.feeds` passes explicit `Net.packet` / `U32.low(count)` terms to match `Net.recv_finds`'s updated non-erased `+packet`/`+count` signature. |
| **P2-4** (`net_mismatch` scope note) | Noted in PR body that `net_mismatch` covers rejection on count/kind disagreement while `net_whole` covers matching acceptance and full reassembly (with `Part.take` resetting `last = 0n` on slot open). |

### PR 3 (`feat/lean4-consensus-laws`, `1|3|5` -> `0|0|0` target)

| Finding | Resolution |
|---|---|
| **P0-1** (Spec drift: `satAdd128` presented as protocol rule) | Removed `satAdd128` completely and formalized exact shipped wrapping `u128` addition `wrapAdd128 a w := (a + w) % 2^128` matching `clang/chain.c:450` and `bend/chain.bend:1225`, proving `wrapAdd128_lt_mod`, `wrapAdd128_exact`, `fork_choice_wrap_u128_mono`, `fork_choice_wrap_u128_strict_inc`, `wrapAdd128_wrap_eq`, `fork_choice_wrap_u128_inverts_iff`, `fork_choice_wrap_u128_safe_below_2p127`, `wrapping_u128_can_invert_fork_choice`, and `wrapping_u128_max_block_inverts_at_2p127`. |
| **P1-1** (`StackBound.lean` single-file `2^16` vs multi-file `2^22` reach cap) | Added `REACH_WORK_PER_BYTE = 2^6` and `BLOCK_FILE_BYTES_MAX = 2^22` (`4,194,304` B), proved `reach_budget_le_block_file_max`, updated `block_stack_ceiling_lt_8GiB` (`16 * 2^28 + 72 * 2^22 = 4,596,957,184 < 8,589,934,592 = 2^33`) and `nanobend_block_stack_under_8GiB` to `2^22`, added `nanobend_reach_budget_stack_under_8GiB`, and removed the unproved `2^20` comment. |
| **P1-2** (`TxCoinFork.lean:187` contract-call overclaim) | Upgraded Part 1 to model the full call-stack + `Busy` re-entrancy locking execution state (`ExecState = ledger + List CallFrame`, `stepSend`, `stepRet`, `stepInst`, `execSteps`, `BusyAligned` preservation) matching `clang/exec.c:193-449` and `clang/state.c:198-207`, with positive (`nested_contract_call_witness`) and negative (`reentrant_send_to_busy_fails`) controls plus explicit Scope Boundaries in `lean/README.md` and PR draft. |
| **P1-3** (`VerifyAxioms.lean` 35 headline vs all public theorems) | Expanded `lean/VerifyAxioms.lean` to run `#print axioms` on **100% (`119/119`)** of public theorems across all 6 modules (`Basic` 50, `SignGuard` 8, `DiffAt` 11, `RewardSupply` 10, `TxCoinFork` 32, `StackBound` 8); programmatic check confirmed 1-to-1 bijection and `119/119` report `does not depend on any axioms`. |
| **P2-1** (`DiffAt.lean:372` `diff_work_ge_one` docstring) | Fixed docstring to state accurately that `diff_work_ge_one` proves `≥ 1` (referencing `diff_work_bounds` for `≤ 2^127`). |
| **P2-2** (`DiffAt.lean:381` counterexample vs old C) | Added explicit pre-fix two's-complement wrapping model (`i64WrapFromInt`, `i64TruncDiv1024`, `oldCWrappedQ`, `oldCWrappedMant`) and proved both reference values (`mant=2046, q=-2^53, work=1`) and exact divergence against pre-fix wraparound (`mant=3070, q=2^53-1, work=2^127`) in `diff_at_counterexample_exact`. |
| **P2-3** (`TxCoinFork.lean:269` `Defn`/`Hash` failure) | Added explicit `BodyStep.fail` constructor covering `Defn`/`Hash` load/work/size failures and runtime aborts triggering rollback in `txApply`. |
| **P2-4** (`lean/README.md` RewardSupply table) | Updated `lean/README.md` table to include all 10 `RewardSupply` theorems (`reward_sum_mono`, `reward_sum_le_total`, `total_supply_lt_2p53`) and exact per-module theorem counts summing to 119. |
| **P2-5** (Filler word `"literally"`) | Removed `"literally"` from `Basic.lean`, `DiffAt.lean`, PR3 commit message, `lean/README.md`, and `KINDELIA_PR_DRAFTS.md`. |

---

## Independent Verification Verdicts

- **PR 2 C Verification (`gcc 16.2.1`):**
  - Loopback UDP `7/7` test suite under `-O1 -g -Wall -Wextra -fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all`: **`PASS` (`7/7`, `sizeof(Part)=32576`, `stderr = 0 B`)**.
  - Loopback UDP `7/7` test suite under `-O2 -Wall -Wextra`: **`PASS` (`7/7`, `sizeof(Part)=32576`, `stderr = 0 B`)**.
  - Full `clang/kindelia.c` build (`-O2 -Wall -Wextra`): **`RC=0`**, `0` new warnings in patched `net.c` lines.
- **PR 2 Bend Verification (`bendlang/bend` under Bun `1.4.5`):**
  - `bend/net.bend`: **`ALL PROOFS CHECK` (`RC=0`)**.
  - `bend/node.bend`: **`ALL PROOFS CHECK` (`RC=0`)**.
  - `bend/PROOF.bend`: checked cleanly past `laws.net_whole` (L17947) and `laws.net_mismatch` (L18014) up to unrelated Base `Map.seek.go` drift at L27508 (with local scratch `base.bend` `Nat.div` shim; identical to unmodified `main`).
- **PR 3 Lean `4.36.0` Verification (Pure-`Init`, `lake-manifest.json` `"packages": []`):**
  - `lake clean && lake build`: **`Build completed successfully (19 jobs)`**, **`0` warnings**.
  - Public-theorem completeness & `#print axioms` (`lake env lean VerifyAxioms.lean`): **`119/119` (`100%`)** exact bijection and **`119/119` `does not depend on any axioms`** (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
  - `lake env leanchecker --fresh` on ALL 8 modules (`KindeliaLaws.Basic`, `KindeliaLaws.SignGuard`, `KindeliaLaws.DiffAt`, `KindeliaLaws.RewardSupply`, `KindeliaLaws.TxCoinFork`, `KindeliaLaws.StackBound`, `KindeliaLaws`, `VerifyAxioms`): **`8/8 RC=0`**.
- **Hygiene, Safety, & Containment Scans:**
  - `aletheia audit-check --safety-scan --include-host-hygiene` on `KINDELIA_PR_DRAFTS.md`: **`PASS`** (`leaks=0`, `safety_findings=0`, `crlf=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import KindeliaLaws` on PR3 `lean/`: **`PASS`** (`files=13`, `lean_files=8`, `lean_findings=0`, `lean_notices=0`, `leaks=0`, `safety_findings=0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene` on PR2 branch checkout: **`PASS`** (`files=36`, `leaks=0`, `safety_findings=0`, `crlf=0`).
  - Forbidden-token regex scan across PR2 log+diff, PR3 log+diff, and `KINDELIA_PR_DRAFTS.md`: **`TOTAL_FORBIDDEN_HITS=0`** (`0` internal IDs, `0` host paths, `0` forbidden tokens, `0` `"literally"`, `0` overstated wording in PR2 prose/commit, `0` `satAdd128`/`saturat` drift in PR3).
  - Hard containment: `0` upstream Kindelia files in `$HOME/Projects/expedition/`; `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` clean on `main` (`git status --ignored --short` empty).
