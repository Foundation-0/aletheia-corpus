# Blinded 2-Architecture Pre-Submission Audit & Submission Report — `kindelia/Kindelia` 3 PRs (R1)

- **Date:** `2026-12-05 UTC`
- **Auditor Role:** `council-kindelia-prs` (`SOP-11`, `SOP-23`, `SOP-24` / `apros`, `H4` N/A — non-RL/non-inference C/Bend/Lean protocol verification)
- **Upstream Target:** `kindelia/Kindelia` `main` (staged base `9ea000c48b4fcb9496a3960213c89840b2289180`; verified live `HEAD` at audit time `034f4b09d10f764bd90608b45c1321d81d2efbff`; `0` duplicate open PRs `#292..#331`; `CLEAN_MERGE=1` on all 3 branches)
- **Source Fork:** `ahrazzle/Kindelia`
- **Input Artifacts:**
  - Build receipt: `$HOME/Projects/expedition/scratch/KINDELIA_PR_BUILD_RECEIPT.md`
  - PR drafts (`apros`-styled): `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: c5c35ad39cf7627f7c1857981681679649997f1bf46ad19d190cceffecfb3d2c`)
- **Raw External Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md`

---

## 1. Per-PR Adjudicated Verdict & Live Submission Summary

| PR | Branch (`ahrazzle/Kindelia`) & Commit SHA | Auditor 1 (`qwen4-max`) | Auditor 2 (`claude-opus-5-5`) | Host Checks | Unified Verdict (`P0\|P1\|P2`) | Live Submission Action |
|---|---|---|---|---|---|---|
| **PR 1** | `fix/diff-at-overflow-and-type-root-oob @ 67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` | `PASS (0\|0\|0)` | `PASS (0\|0\|1)` | `PASS` | **`PASS (0\|0\|1)`** | **SUBMITTED LIVE:** https://github.com/kindelia/Kindelia/pull/332 (`OPEN`, `MERGEABLE`) |
| **PR 2** | `fix/net-recv-part-spoof-kind @ 32a2e2a504f8f2e708b07e59b883f580f05e33f6` | `PASS (0\|0\|1)` | `HOLD (0\|1\|3)` | `PASS` | **`HOLD (0\|1\|4)`** | **HELD (NOT SUBMITTED)** — code is `0\|0`, commit/PR wording hotfix required |
| **PR 3** | `feat/lean4-consensus-laws @ 61b4ee6d4c8007ce7383310f560823550a0bb999` | `HOLD (0\|3\|2)` | `HOLD (1\|2\|5)` | `PASS` | **`HOLD (1\|3\|5)`** | **HELD (NOT SUBMITTED)** — spec drift (`u128` fork choice) & scope fixes required |

**Gate Rule Enforced:** Only PRs scoring `P0 == 0` and `P1 == 0` across BOTH blinded external auditors and deterministic host checks are submitted. PR 1 cleared unanimously and was opened live as `kindelia/Kindelia#332`. PR 2 and PR 3 were held cleanly with exact `file:line` findings for targeted hotfixes prior to R2 re-audit.

---

## 2. External Auditor Provenance & Blindness Controls

- **Snapshot Isolation:** Exported read-only diffs, patched sources, commit logs, PR submission text, and upstream references (`SPEC.md`, `PAPER.md`, `block.bend`, `sign.c`, `sign.bend`, `tx.c`, `tx.bend`, `chain.c`, `chain.bend`) into `$HOME/.cache/aletheia-snaps/kindelia_prs_audit/r1/`, locked read-only (`chmod -R a-w`), and deleted completely post-verdict (`SNAP_GONE=1`). Zero upstream source files were copied into `$HOME/Projects/expedition/`.
- **Clean-Prompt Verification:** Regex scan confirmed `CLEAN_PROMPT=1` (`0` model/vendor/tier/CLI/internal-ID/host-path/license tokens in prompt).
- **Auditor 1 (`qwen` CLI -> `qwen4-max`):** Invoked via `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`); `rc=0`, `646.9s`, `69` turns / `69` RO tool calls, `route=PASS`, `h4=PASS`.
- **Auditor 2 (`claude` CLI -> `claude-opus-5-5`):** Invoked via `ext_worker_run.py --cli claude --model claude-opus-5-5 --read-only --thinking low --timeout 600` (`-p --model claude-opus-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`); `rc=0`, `221.4s`, `62` turns / `46` RO tool calls, `route=PASS`, `h4=PASS`.

---

## 3. Independent Deterministic Host Verification (`$0`)

1. **Upstream Freshness & Mergeability:**
   - `kindelia/Kindelia` `main` advanced 2 commits (`08bf344a`, `034f4b09` in `clang/nanobend.c`, removing dead `HELD_SLOT`/`HELD_COND` and updating comments) since `9ea000c4`.
   - `git merge-tree --write-tree upstream/main <branch>` confirmed `CLEAN_MERGE=1` for all 3 branches.
   - `gh pr list -R kindelia/Kindelia --state open` (`#292..#331`, 25 open PRs) confirmed `0` duplicate or overlapping PRs.
   - `git ls-remote origin` confirmed exact commit SHA parity between local work clone and `ahrazzle/Kindelia`.
2. **Hygiene, Safety, & Forbidden-Token Scans:**
   - `aletheia audit-check --safety-scan --include-host-hygiene` **PASS** on all 5 staged targets (`KINDELIA_PR_DRAFTS.md`, `pr1.diff`, `pr2.diff`, `pr3.diff`, and `pr3/lean` with `--lean-audit --allow-project-import KindeliaLaws`: `13` files / `8` `.lean`, `lean_findings=0`, `lean_notices=0`, `leaks=0`, `safety_findings=0`, `crlf=0`).
   - Explicit regex scan across all 3 diffs, commit logs, `lean/`, and `KINDELIA_PR_DRAFTS.md` for internal IDs (`Track S*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `P447`, `EXP-*`, `Aletheia`), host paths, secrets/tokens, model/CLI names, and `license`/`LICENSE`: **`TOTAL_FORBIDDEN_HITS=0`**.
3. **Independent C Compile Check (PR 1 & PR 2):**
   - `gcc -O2 -Wall -Wextra clang/kindelia.c -lm -lpthread` compiled cleanly (`RC=0`) on exported trees of both PR 1 (`67604bff`) and PR 2 (`32a2e2a5`) with `0` new warnings in any patched lines (`96` baseline warnings each).
4. **Independent Lean 4.36.0 Kernel Replay (PR 3):**
   - Clean copy build (`lake build`): **`Build completed successfully (19 jobs)`**, `0` warnings, `lake-manifest.json` `"packages": []`.
   - `lake env lean VerifyAxioms.lean`: **`35/35`** listed theorems printed `does not depend on any axioms` (`0` non-clean lines).
   - `lake env leanchecker --fresh KindeliaLaws`: **`RC=0`**.
   - `lake env leanchecker --fresh VerifyAxioms`: **`RC=0`**.
5. **External Prose (`apros`) Check:**
   - Reviewed `KINDELIA_PR_DRAFTS.md` and `lean/README.md` against `apros` (`SKILL.md` & formal technical register): concise, proposition-first, zero stock intros/marketing hype/invented `"we"`, zero license mentions, zero internal IDs. PR 1 prose passed cleanly (`0 P0 | 0 P1`); PR 2 and PR 3 have factual/scope overstatements documented below under P0/P1.

---

## 4. Detailed Adjudicated Findings by PR

### PR 1 — `fix/diff-at-overflow-and-type-root-oob` (`PASS: P0=0 | P1=0 | P2=1`) -> **LIVE `#332`**

- **P0:** None.
- **P1:** None.
- **P2-1 (Advisory, Auditor 2):** `KINDELIA_PR_DRAFTS.md:17` notes overflow `(and on time - START when time lies near 2^63)`. While accurate as an example (`time = 2^63, START = 1`), signed subtraction can also overflow more generally when `(int64_t)time - (int64_t)START` or the outer `height - (...)` falls outside `int64_t`. Non-blocking; exact formula, counterexample (`mant=3070`, `work=2^127` vs `mant=2046`, `work=1`), `diff_at` parity across all `2^64` inputs, `diff_work`/`diff_meets` UB-freedom, and `type_root` + sibling `SAME[...]` completeness (`type_equal:1383`, `type_new:1111`) all independently verified by both auditors.
- **Live Submission:** Opened cleanly via standalone `gh pr create` at **https://github.com/kindelia/Kindelia/pull/332** (`state=OPEN`, `mergeable=MERGEABLE`, `headRefOid=67604bff1154fc3b33ad3c0d1a9afdee5c2b6283`).

### PR 2 — `fix/net-recv-part-spoof-kind` (`HOLD: P0=0 | P1=1 | P2=4`)

- **Code Quality:** Both auditors independently verified **zero code defects (`0 P0 | 0 P1`)** across `clang/net.c`, `bend/net.bend`, `bend/LAWS.bend`, and `bend/PROOF.bend` — exact C/Bend semantic parity, zero regressions (`count=1..32`, out-of-order, zero-length final chunk, duplicates, recycled slots), `0 B` added to `sizeof(Part)`, zero new DoS/memory leaks, and sound non-vacuous `law net_mismatch`.
- **P0:** None.
- **P1-1 (Overstated security framing in PR body & commit message — Auditor 2, Host-Confirmed):**
  - **Locations:** `KINDELIA_PR_DRAFTS.md:47-51` and PR2 commit message (`32a2e2a5`, lines 10-12).
  - **Evidence:** `peer->parts` is strictly per-peer and allocated only for a `known` peer (`clang/net.c:283-295`). The same peer already supplies `packet[0]` (`*kind`) on every packet and could directly send a well-formed `'t'` message with arbitrary bytes; the stale `last` and buffered bytes also come exclusively from that same peer's prior message. Framing this as a "spoofed-kind delivery" overstates cross-peer security impact.
  - **Minimal Fix:** Reframe both the commit message and PR body accurately as a **multi-packet reassembly consistency / stale-length corruption fix** (preventing a peer's mismatched `count`/`kind` fragments from mixing into an open part or combining with a recycled slot's stale `part->last`).
- **P2-1 (Test count mismatch — Auditor 2, Host-Confirmed):** `KINDELIA_PR_DRAFTS.md:63` states "all 7 tests pass" but enumerates only 6 scenarios. Reconcile count or list the 7th scenario.
- **P2-2 (File attribution nit — Auditor 1, Host-Confirmed):** `KINDELIA_PR_DRAFTS.md:57` and commit message attribute the `net_whole` update to both `bend/LAWS.bend` and `bend/PROOF.bend`; only `PROOF.bend`'s `laws.net_whole` proof changed (`LAWS.bend` only gained `net_mismatch`).
- **P2-3 (`Net.feeds` hunk note — Auditor 2):** Note briefly in the PR body that `bend/PROOF.bend` `Net.feeds` was updated to match `Net.recv_finds`'s updated `+packet`/`+count` signature.
- **P2-4 (`net_mismatch` scope — Auditor 2):** Optionally note that `net_mismatch` covers the rejection path while `net_whole` covers matching acceptance; a companion check for `last = 0` on slot open is optional.

### PR 3 — `feat/lean4-consensus-laws` (`HOLD: P0=1 | P1=3 | P2=5`)

All 35 audited theorems compile cleanly (`0` warnings, `[]` axioms, `leanchecker --fresh RC=0`), and `SignGuard`, `DiffAt`, and `RewardSupply` match `SPEC.md` and C/Bend accurately. However, both blinded auditors independently converged on **1 P0 spec drift** and **3 P1 fidelity/scope defects** that must be hotfixed before submission:

- **P0-1 (Spec Drift: Saturating `u128` Fork Choice Presented as Protocol Rule — Auditor 2 `P0`, Auditor 1 `P1-1`, Host-Confirmed):**
  - **Locations:** `lean/KindeliaLaws/TxCoinFork.lean:11-14, 391-452`, `lean/README.md:13`, `KINDELIA_PR_DRAFTS.md:86`, PR3 commit message (`61b4ee6d`, lines 21-22).
  - **Evidence:** Both `clang/chain.c:450` (`l.work += diff_work(diff);`) and `bend/chain.bend:1225` (`word.U128.add(Link.work(parent), block.Diff.work(d))`) perform **wrapping** `u128` addition modulo `2^128`. `SPEC.md §13 Gap 15` (`SPEC.md:913-914`) notes that wrapping requires `2^127` hashes and does not prescribe saturating addition. Presenting `satAdd128` / `fork_choice_sat_u128_*` as the shipped protocol rule is direct spec drift.
  - **Minimal Fix:** Formalize the actual wrapping `u128` accumulator `(a + w) % 2^128` (proving exactness and strict monotonicity whenever `a + w < 2^128`, alongside the wrapping-inversion witness `wrapping_u128_can_invert_fork_choice`), and if `satAdd128` is retained at all, explicitly label it as a **proposed hardening** for Gap 15 rather than current client behavior across `TxCoinFork.lean`, `README.md`, commit message, and PR body.
- **P1-1 (`StackBound.lean` Uses Single-File `2^16` Limit Instead of Multi-File `2^22` Reach Budget — BOTH Auditors `P1`, Host-Confirmed):**
  - **Locations:** `lean/KindeliaLaws/StackBound.lean:27-28, 143-156`, `lean/README.md:14, 20`, `KINDELIA_PR_DRAFTS.md:87`.
  - **Evidence:** `SPEC.md §2` sets `< 2^16` per single file and prices `reach` at `2^6` work per file byte against `2^28` block work, allowing up to `2^28 / 2^6 = 2^22` (4,194,304) total reached file bytes per block (`SPEC.md §13 Gap 26` illustrates `226 * 15,164 = 3,427,064` bytes). `StackBound.lean:156` restricts `hfile : tr.fileBytes ≤ 2^16`, and its comment (`:144`) makes an unproved "16 files (`2^20`)" aside.
  - **Minimal Fix:** Replace the `2^16` block-level bound with the true protocol reach ceiling `BLOCK_FILE_BYTES_MAX = 2^22` (the headroom inequality still holds cleanly: `16 * 2^28 + 72 * 2^22 = 4,596,957,184 < 8,589,934,592 = 2^33`), remove the arbitrary `2^20` comment, and update `README.md` and the PR draft to match.
- **P1-2 (`TxCoinFork.lean:186-187` Overclaims Contract Calls — Auditor 2 `P1`, Host-Confirmed):**
  - **Locations:** `lean/KindeliaLaws/TxCoinFork.lean:186-187`, `lean/README.md:19`, `KINDELIA_PR_DRAFTS.md:86`.
  - **Evidence:** `stepSend_conserves_coin` docstring claims conservation "including self-sends, new accounts, and contract calls", whereas the Lean model has no contract `main` execution, no `Busy` re-entrancy locking during execution, and no nested contract `Send` actions (unlike `bend/LAWS.bend:498-502`).
  - **Minimal Fix:** Drop "and contract calls" from `TxCoinFork.lean:187` and document the omitted contract-`main` execution explicitly in `lean/README.md` Scope Boundaries and the PR body.
- **P1-3 (`VerifyAxioms.lean` Overclaims "every public theorem" / "all 35 public theorems" — Auditor 1 `P1-3`, Auditor 2 `P2`, Host-Confirmed):**
  - **Locations:** `lean/VerifyAxioms.lean:5`, `lean/README.md:15`, `KINDELIA_PR_DRAFTS.md:78, 88`, PR3 commit message.
  - **Evidence:** Only the 35 headline theorems are printed in `VerifyAxioms.lean`; ~60+ public helper lemmas across `Basic.lean`, `SignGuard.lean`, `DiffAt.lean`, `TxCoinFork.lean`, and `StackBound.lean` are not listed (though transitive dependencies of the 35 are transitively axiom-free).
  - **Minimal Fix:** Either audit every public `theorem` in `VerifyAxioms.lean` or reword cleanly to "all 35 headline theorems".
- **P2s (5 Verified Non-Blocking Polish Items):**
  - `DiffAt.lean:372-373`: `diff_work_ge_one` docstring mentions "at most `2^127`", though only `≥ 1` is proved there (`≤ 2^127` is in `diff_work_bounds`).
  - `DiffAt.lean:16-17, 381-391`: `diff_at_counterexample_exact` checks only the reference formula without modeling the old buggy C signed subtraction; rename/rephrase or model the old C overflow explicitly.
  - `TxCoinFork.lean:269`: Note that `Defn`/`Hash` can fail (covered by the rollback branch) rather than appearing infallible.
  - `lean/README.md:12`: RewardSupply table lists 7 of 10 audited theorems (add `reward_sum_mono`, `reward_sum_le_total`, `total_supply_lt_2p53`).
  - `pr3_commits.txt:8-9` & `DiffAt.lean:10`: Drop filler word `"literally"` from `"literally zero axioms"`.
- **Refuted / Closed Auditor Note:** Auditor 2 flagged `TxCoinFork.lean:6,315` (`clang/exec.c:375-448`) as uncheckable against staged refs; host verification against `upstream/main @ 034f4b09:clang/exec.c` confirmed `tx_apply` spans lines `373-449` with body `375-448` (**exact match, closed**).

---

## 5. Snapshot Cleanup & Containment Receipt

- **Audit Snapshot (`$HOME/.cache/aletheia-snaps/kindelia_prs_audit/`):** Completely deleted post-verdict (**`SNAP_GONE=1`**).
- **Isolated Work Clone (`$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia`):** Retained cleanly on `main` (working tree clean) exclusively because PR 2 and PR 3 are held for hotfix, per brief rule 5.
- **Containment:** Zero upstream `kindelia/Kindelia` source files exist inside `$HOME/Projects/expedition/`.
