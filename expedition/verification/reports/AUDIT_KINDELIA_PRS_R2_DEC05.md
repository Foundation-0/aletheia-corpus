# Blinded 2-Architecture R2 Delta Audit & Submission Report — `kindelia/Kindelia` PR2 & PR3

- **Date:** `2026-12-05 UTC`
- **Auditor Role:** `council-kindelia-r2` (`SOP-11`, `SOP-23`, `SOP-24` / `apros`, Pareto Tier-P1 panel, `H4` N/A — non-RL/non-inference C/Bend/Lean protocol verification; `0` `opencode-go`, `0` `grok`)
- **Upstream Target:** `kindelia/Kindelia` `main` (base `9ea000c48b4fcb9496a3960213c89840b2289180`; verified live `HEAD` `034f4b09d10f764bd90608b45c1321d81d2efbff`; `0` duplicate open PRs `#292..#332`; PR1 `#332` already live & untouched; `CLEAN_MERGE=1` on both PR2 and PR3)
- **Source Fork:** `ahrazzle/Kindelia`
- **Input Artifacts:**
  - R2 Hotfix Receipt: `$HOME/Projects/expedition/scratch/KINDELIA_PR23_HOTFIX_R2_RECEIPT.md` (`sha256: 217a2cd9...`)
  - PR Drafts (`apros`-styled): `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 26d7576042d7b17a2eed671ee33c9cb24c7a14473026fe59a70fb4c33ecb9216`)
  - Raw R2 External Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R2_CRITIQUES.md`

---

## 1. Per-PR Adjudicated Verdict & Live Submission Summary

| PR | Branch (`ahrazzle/Kindelia`) & Commit SHA | Auditor 1 (`deepseek/deepseek-v4.1-flash-1017`) | Auditor 2 (`claude-sonnet-5-5`) | Host Checks | Unified Verdict (`P0\|P1\|P2`) | Live Submission Action |
|---|---|---|---|---|---|---|
| **PR 2** | `fix/net-recv-part-spoof-kind @ a58263c9d847468ebe016ec39ef71701defb5f1c` | `PASS (0\|0\|3)` | `PASS (0\|0\|7)` | `PASS` | **`PASS (0\|0\|7)`** | **SUBMITTED LIVE:** https://github.com/kindelia/Kindelia/pull/333 (`OPEN`, `MERGEABLE`) |
| **PR 3** | `feat/lean4-consensus-laws @ 1a324f581c58188198ed44e9112341e80ddb3e73` | `HOLD (0\|1\|6)` | `HOLD (0\|2\|11)` | `PASS` (build/axioms/leanchecker) + **2 P1s confirmed** | **`HOLD (0\|2\|10)`** | **HELD (NOT SUBMITTED)** — math/proofs `0\|0`, 2 fast doc/citation P1s remain |

**Gate Rule Enforced (`SOP-23`):** Only PRs scoring `P0 == 0` and `P1 == 0` across BOTH blinded external auditors and deterministic host checks are submitted. PR 2 cleared unanimously (`0 P0 | 0 P1`) and was opened live as `kindelia/Kindelia#333`. PR 3 closed **100% of R1 findings** (`1 P0`, `3 P1`, `5 P2`) with zero mathematical, soundness, or axiom defects, and is held strictly on **2 fast documentation/citation `P1`s** independently caught by the R2 blinded panel (PR1 `#332` unmerged dependency wording in `DiffAt.lean`, and `PAPER.md` single-typechecker rationale attribution).

---

## 2. External Auditor Provenance & Blindness Controls (Tier-P1 Panel)

- **Snapshot Isolation:** Exported read-only 3-dot diffs (`upstream/main...<branch>`), patched PR2/PR3 sources, full `lean/` tree, commit logs, PR submission text, and upstream references (`SPEC.md`, `PAPER.md`, `clang/{net.c,block.c,block_pr1_patched.c,sign.c,exec.c,state.c,chain.c,tx.c}`, `bend/{net.bend,block.bend,chain.bend,state.bend,tx.bend,LAWS.bend}`) into `$HOME/.cache/aletheia-snaps/kindelia_pr23_r2_audit/r2/`, locked `chmod -R a-w`, verified `0` writable files post-run, and deleted completely post-verdict (`SNAP_GONE=1`). Zero upstream source files were placed in `$HOME/Projects/expedition/`.
- **Clean-Prompt Verification:** Regex verification confirmed `CLEAN_PROMPT=1` (`8,250 B`, `sha256: 0a0a604656ee791f7d8f4b3b2da5219a63433bc3d1112526251dd83a5220ce20`; `0` model/vendor/tier/CLI/internal-ID/host-path/legal tokens).
- **Auditor 1 (`hermes` CLI -> `deepseek/deepseek-v4.1-flash-1017`, Saturday off-peak Tier-P1):** Invoked via `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 600`; `rc=0`, `412.1s`, `29` API calls, `route=PASS`, `h4=PASS`.
- **Auditor 2 (`claude` CLI -> `claude-sonnet-5-5`, Tier-P1):** Invoked via `ext_worker_run.py --cli claude --model claude-sonnet-5-5 --read-only --thinking low --scope pure-lean --timeout 600` (`-p --model claude-sonnet-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`); `rc=0`, `325.6s`, `63` assistant turns / `47` RO tool calls, `route=PASS`, `h4=PASS`.

---

## 3. Independent Deterministic Host Verification (`$0`)

1. **Upstream Freshness, SHAs, & Mergeability:**
   - `kindelia/Kindelia` `main` remained at `034f4b09d10f764bd90608b45c1321d81d2efbff`.
   - `git ls-remote origin` confirmed exact SHAs (`a58263c9d847468ebe016ec39ef71701defb5f1c` for PR2; `1a324f581c58188198ed44e9112341e80ddb3e73` for PR3; `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` untouched on live PR1 `#332`).
   - `git merge-tree --write-tree upstream/main <branch>` confirmed `CLEAN_MERGE=1` on both branches.
   - `gh pr list -R kindelia/Kindelia --state open` (`#292..#332`) confirmed `0` duplicate or overlapping PRs.
2. **Hygiene, Safety, & Forbidden-Token Scans:**
   - `aletheia audit-check --safety-scan --include-host-hygiene` **PASS** on `KINDELIA_PR_DRAFTS.md` (`files=1`, `leaks=0`, `safety_findings=0`, `path_findings=0`, `crlf=0`), `pr2.diff` (`PASS`), `pr3.diff` (`PASS`), and `pr3/lean/` with `--lean-audit --allow-project-import KindeliaLaws` (`files=13`, `lean_files=8`, `lean_findings=0`, `lean_notices=0`, `leaks=0`, `safety_findings=0`).
   - Regex scan across `KINDELIA_PR_DRAFTS.md`, PR2/PR3 diffs and commit logs, and all 13 `lean/` files confirmed **`TOTAL_FORBIDDEN_HITS=0`** (`0` internal IDs, `0` host paths, `0` legal/copyright/SPDX headers, `0` `"literally"`, `0` `satAdd128`/`saturat` drift in PR3, `0` cross-peer spoofing prose in PR2).
3. **Independent C Compile Check (PR 2):**
   - Full `clang/kindelia.c` build under `gcc -O2 -Wall -Wextra -lm -lpthread` compiled cleanly (`RC=0`, `UP_WARN=21`, `PR2_WARN=21`, `0` new warnings in patched `clang/net.c` lines; only pre-existing `addr_read` at `net.c:144`).
   - Full `clang/kindelia.c` build under `gcc -O1 -g -Wall -Wextra -fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all` compiled cleanly (`RC=0`).
4. **Independent Lean `4.36.0` Kernel & Bijection Replay (PR 3, in `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia/lean`):**
   - `lake clean && lake build`: **`Build completed successfully (19 jobs)`**, `0` warnings, `lake-manifest.json` `"packages": []`.
   - `lake env lean VerifyAxioms.lean` + programmatic public-theorem bijection check: **`EXACT_BIJECTION_ZERO_AXIOMS=PASS 119/119`** (`Basic` 50, `SignGuard` 8, `DiffAt` 11, `RewardSupply` 10, `TxCoinFork` 32, `StackBound` 8; `missing=0`, `extra=0`, `dups=0`, `non_clean=0` — every public theorem prints `does not depend on any axioms`).
   - `lake env leanchecker --fresh` on ALL 8 modules (`KindeliaLaws.Basic`, `KindeliaLaws.SignGuard`, `KindeliaLaws.DiffAt`, `KindeliaLaws.RewardSupply`, `KindeliaLaws.TxCoinFork`, `KindeliaLaws.StackBound`, `KindeliaLaws`, `VerifyAxioms`): **`8/8 RC=0`**.
5. **Upstream `word.U128.add` & Line-Citation Cross-Checks:**
   - Verified `upstream/main:bend/word.bend:487-492` (`U128.add` wraps modulo `2^128` via `U64.add(U64.add(b, d), carry)`), `clang/chain.c:450`, `bend/chain.bend:1225`, `clang/exec.c:193-449`, `clang/state.c:198-207`, `PAPER.md:117-121, 483-485`, `SPEC.md:854-857, 987-994`, and `clang/net.c:56-95, 222, 282-310`.
6. **External Prose (`apros`) Verification:**
   - Checked PR2 & PR3 drafts in `KINDELIA_PR_DRAFTS.md` and `lean/README.md` against `apros` (`SKILL.md` + `references/source-examples.md`): concise, proposition-first technical register, zero stock intros/hype/invented team pronouns, zero internal IDs or host paths. PR2 cleared cleanly and was submitted live; PR3 has the 2 factual/citation P1 fixes below (plus dropping `"our"` at `DiffAt.lean:114`).

---

## 4. R1 Closure Verification & Detailed R2 Adjudicated Findings

### PR 2 — `fix/net-recv-part-spoof-kind` (`PASS: P0=0 | P1=0 | P2=7`) -> **LIVE `#333`**

- **R1 Findings Closed (`5/5` Verified):**
  - `R1 P1-1` (security framing): Reframed cleanly in both commit `a58263c9` and `KINDELIA_PR_DRAFTS.md:45-51` as per-peer reassembly consistency and stale-`part->last` corruption (`0` cross-peer claims).
  - `R1 P2-1..4`: All 7 loopback UDP tests explicitly listed (`1..7`), `LAWS.bend` vs `PROOF.bend` attribution cleanly separated, `Net.feeds` `+packet`/`+count` signature update documented, and `net_mismatch` / `net_whole` scope noted.
- **P0:** None.
- **P1:** None.
- **Deduplicated Non-Blocking P2 Advisories (`7`):**
  1. `clang/net.c:87, 222, 283`: `Part parts[8]` is statically embedded inside every `Peer` struct and gated for *use* (rather than dynamically "allocated") only for `known` peers (Auditor 1 P2-1, host-confirmed).
  2. `KINDELIA_PR_DRAFTS.md:47` & commit msg: `clang/net.c:283-295` are patched-file line numbers (`282-294` on `upstream/main`) (Auditor 2 P2-2, host-confirmed).
  3. `KINDELIA_PR_DRAFTS.md:58`: `laws.net_whole` opens from `Part.zero()` (`last = 0n` already), so the `last = 0n` reset on recycled slots is exercised by loopback test 7 rather than by `net_whole` (Auditor 1 P2-2, host-confirmed).
  4. `KINDELIA_PR_DRAFTS.md:62-71`: The 7-test loopback UDP harness is run locally and not committed in the PR diff (Auditor 2 P2-3).
  5. `clang/net.c:302-304`: Same-name slot with differing `count`/`kind` is dropped until LRU eviction rather than reopened (intended behavior matching `law net_mismatch`; Auditor 2 P2-1).
  6. `bend/LAWS.bend:971` (`pr2.diff:27`): Conclusion line is ~96 columns vs ~80-column style in neighboring laws (Auditor 2 P2-4).
  7. `KINDELIA_PR_DRAFTS.md:72-74` & branch name: `bend/PROOF.bend` check transcript is summarized rather than attached (Auditor 1 P2-3); branch name `fix/net-recv-part-spoof-kind` retains `"spoof"` while title/body accurately disclaim cross-peer spoofing (Auditor 2 H2).
- **Live Submission:** Opened via standalone `gh pr create` at **https://github.com/kindelia/Kindelia/pull/333** (`state=OPEN`, `mergeable=MERGEABLE`, `headRefOid=a58263c9d847468ebe016ec39ef71701defb5f1c`), using the verbatim `apros`-verified PR2 title and body (`KINDELIA_PR_DRAFTS.md:41, 45-74`, internal draft banner stripped).

### PR 3 — `feat/lean4-consensus-laws` (`HOLD: P0=0 | P1=2 | P2=10`)

- **R1 Findings Closed (`9/9` Verified by BOTH Auditors + Host):**
  - `R1 P0-1` (wrapping `u128` fork choice): `satAdd128` removed completely; `wrapAdd128 a w := (a + w) % 2^128` and all 9 wrapping theorems verified exact, non-vacuous, and faithful to `clang/chain.c:450`, `bend/chain.bend:1225`, and `bend/word.bend:487-492`.
  - `R1 P1-1` (`StackBound` `2^22` multi-file reach cap): `REACH_WORK_PER_BYTE = 2^6`, `BLOCK_FILE_BYTES_MAX = 2^22`, `reach_budget_le_block_file_max`, and `16 * 2^28 + 72 * 2^22 = 4,596,957,184 < 2^33` verified exact.
  - `R1 P1-2` (`TxCoinFork` call stack + `Busy` re-entrancy locking): Full `ExecState`, `CallFrame`, `stepSend`, `stepRet`, `stepInst`, `execSteps`, `BusyAligned`, `nested_contract_call_witness`, and `reentrant_send_to_busy_fails` verified faithful to `clang/exec.c:193-449` and `clang/state.c:198-207`.
  - `R1 P1-3` (`VerifyAxioms.lean` completeness): Expanded to `119/119` (`100%` bijection with all public theorems), all `[]` axioms, `leanchecker --fresh 8/8 RC=0`.
  - `R1 P2-1..5`: `diff_work_ge_one` docstring fixed, explicit pre-fix C model (`oldCWrappedQ`/`oldCWrappedMant`) added and hand-verified in `diff_at_counterexample_exact`, `BodyStep.fail` added, `README.md` RewardSupply table completed (all 10 theorems), and `"literally"` removed everywhere.
- **P0:** None. (Zero unsoundness, zero vacuity, zero axiom leaks.)
- **R2 Blocking `P1` Findings (`2` — Both Host-Confirmed; Pure Doc/Citation Fixes, ~10 Lines Total):**
  1. **`P1-1` (`DiffAt.lean` cites unmerged PR `#332` formula as current `clang/block.c:89-103` — BOTH Auditors `P1`, Host-Confirmed):**
     - **Locations:** `lean/KindeliaLaws/DiffAt.lean:6, 16-18, 43-44`, `lean/README.md:11`, `KINDELIA_PR_DRAFTS.md:91`, PR3 commit message.
     - **Evidence:** `DiffAt.lean:6` cites `clang/block.c:89-103` and `:43-44` calls `diffQ` the "Overflow-free C formula", while calling upstream's signed formula `"pre-fix"`. On `kindelia/Kindelia:main` (`034f4b09`), PR `#332` is still OPEN (unmerged), so `clang/block.c:89-94` currently contains the signed formula that `diff_at_counterexample_exact` proves divergent; `diff_at_matches_bend_q` proves parity with `bend/block.bend:106-112`.
     - **Minimal Fix:** Clarify in `DiffAt.lean:5-18, 43-44`, `lean/README.md:11`, `KINDELIA_PR_DRAFTS.md:91`, and PR3 commit message that `diffQ` models `bend/block.bend:106-112` (exact parity proved in `diff_at_matches_bend_q`) and the overflow-free unsigned-shift C formula proposed in `#332` (while `diffWork` matches `clang/block.c:97-103` and `bend/block.bend:129-154`, and `oldCWrappedQ`/`oldCWrappedMant` models current `main` `clang/block.c:89-94`).
  2. **`P1-2` (Single-typechecker rationale misattributed to `PAPER.md` — Auditor 2 `P1`, Host-Confirmed):**
     - **Locations:** `lean/README.md:3`, `KINDELIA_PR_DRAFTS.md:85`.
     - **Evidence:** Both state `` `PAPER.md` (§1.4, §5) calls for consensus proofs mirrored in both Bend and Lean so that protocol safety does not rest on a single typechecker ``. Host verification of `upstream_refs/PAPER.md:117-121` and `:483-485` confirms §1.4 says consensus is *"designed to be specified by formal laws in Bend and proved across mirrored clients in Bend and Lean"* and §5 lists those proofs as *"not built yet"*; neither section states the single-typechecker rationale.
     - **Minimal Fix:** Rewrite to accurately reflect `PAPER.md`: "`PAPER.md` (§1.4, §5) plans consensus proofs in Lean alongside Bend and lists them as not yet built." (Any independent-checker motivation should be phrased in the author's own voice rather than attributed to `PAPER.md`.)
- **Deduplicated Non-Blocking P2 Advisories (`10` — Optional Cleanups During R3 Hotfix):**
  1. `StackBound.lean:8-10`: Verbatim `SPEC.md:854-857` quote elides `(measured with no call inlined, 5.33 to 15.56 a work; not proved)` — keep parenthetical or mark elision, and note clearly in header/README that the `16`/`72` rates are assumed constants (Auditors 1 & 2).
  2. `StackBound.lean:31-32`: Unused `FILE_BYTES_MAX := 2 ^ 16` conflicts with strict `"< 2^16"` docstring — remove dead definition (Auditors 1 & 2).
  3. `StackBound.lean:34-37` & `lean/README.md:14, 21`: Note `2^22` is *derived* from `SPEC.md §2` (`2^28 / 2^6`), and clarify `§13 Gap 26` (`SPEC.md:987-994`) is the separate open machine-code memory bound (Auditors 1 & 2).
  4. `TxCoinFork.lean:372-388` & `lean/README.md:19`: Note in Scope Boundaries that the model uses `Nat` (whereas `LAWS.bend` `tx_coin` is mod `2^64`, justified by `reward_sum < 2^53`), and assumes depth-1 `tx->from` stays `USER` across step 2 (strictly stronger than `exec.c:240-246`, only reachable via SHA3 preimage `Inst` at `fromAddr`) (Auditors 1 & 2).
  5. `TxCoinFork.lean:875-878` & `lean/README.md:20`: Cite `bend/word.bend:487-492` for `word.U128.add` wrapping (host-verified) and note Part 2 models single-step wrapping work addition (not tie-breaking/chain-level folds) (Auditors 1 & 2).
  6. `DiffAt.lean:114`: Remove `"our"` ("Exact parity theorem: unsigned-shift `diffQ ux`...") (Auditor 1).
  7. `lean/README.md:11`: Mention `level < 2^32` hypothesis on `diff_expo_no_i64_overflow` (matching C `u32 LEVEL` at `clang/tx.c:70`; Bend uses `U64`) (Auditor 2).
  8. `lean/README.md:10`: Note `SignGuard` proves up to per-chain tops (final `H(tops)` key hash implied by congruence) (Auditor 2).
  9. `lean/README.md` (`Basic` row): Note `Nat.div`/`Nat.mod` zero-axiom helpers rely on pinned Lean `4.36.0` `Init` internals (`Nat.div.go.eq_def`, `Nat.modCore.go.eq_def`, `Nat.div_rec_fuel_lemma`) (Auditor 1).
  10. `KINDELIA_PR_DRAFTS.md:85` / `lean/README.md`: Lead with headline laws vs helper count (`119` includes 50 `Basic` helpers) and avoid repeating the axiom list 4 times (Auditor 2 H4).

---

## 5. Snapshot Cleanup & Containment Receipt

- **R2 Audit Snapshot (`$HOME/.cache/aletheia-snaps/kindelia_pr23_r2_audit/`):** Completely deleted post-verdict (**`SNAP_GONE=1`**).
- **Isolated Work Clone (`$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia`):** Retained cleanly on `main` (`git status --ignored --short` empty, `WORK_CLEAN=1`) strictly because PR 3 is held for its ~10-line R3 doc/citation hotfix (per brief rule 4).
- **Containment:** Zero upstream `kindelia/Kindelia` source files exist inside `$HOME/Projects/expedition/`.
