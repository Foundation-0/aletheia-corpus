# Assignment: Kindelia PR2 & PR3 R2 Hotfix — Exact Code/Spec Parity & `apros` Wording (`$0.00`)

## Context
- PR1 (`fix/diff-at-overflow-and-type-root-oob`) PASSED (`0|0|1`) and is **LIVE** at `https://github.com/kindelia/Kindelia/pull/332` — DO NOT touch PR1!
- Isolated repo clone already exists cleanly on `main` at `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` (**HARD CONTAINMENT:** 0 upstream files in `$HOME/Projects/expedition/`; 0 license mentions!).
- **Inputs (`<=120L` slices):**
  - `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PRS_R1_DEC05.md` (`sha256: 0150cdb1...`)
  - `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md` (`sha256: 59c5b465...`)
  - `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`SOP-24` mandatory on PR drafts, commit messages, and `lean/README.md`!)

## Mandatory Closures (`$0.00`, DO NOT open upstream PRs yet — push to fork `ahrazzle/Kindelia` for fast R2 delta audit!)
1. **PR2 (`fix/net-recv-part-spoof-kind` — currently `0|1|4`, code already `0|0`!):**
   - Fix `P1` wording in `KINDELIA_PR_DRAFTS.md` (lines 47-51) and amend/reword the PR2 commit message so it accurately describes the **same-peer / per-peer reassembly corruption & stale-`last` mismatched-count kind overwrite** (NEVER overstating it as cross-peer spoofing!).
   - Fix all `4/4 P2` items from `BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md` (including listing all 7 tests accurately instead of 6 and exact `net_whole` attribution!).
   - Re-verify `7/7` C UDP `ASan+UBSan` (`stderr == ""`) + Bend proofs `ALL PROOFS CHECK`, `apros` voice, `0` internal IDs/host paths/license mentions.
   - Force-push cleanly to `origin fix/net-recv-part-spoof-kind` (since no upstream PR is open yet!).
2. **PR3 (`feat/lean4-consensus-laws` — currently `1|3|5`):**
   - **P0 (`TxCoinFork.lean:391-452`):** Inspect actual `chain.c:450` & `chain.bend:1225` in the isolated clone and fix `TxCoinFork.lean` so it models **actual wrapping `u128` semantics** (proving the exact wrapping law / overflow characterization — or clearly distinguishing actual wrapping vs saturating with exact C/Bend parity; ZERO spec drift!).
   - **P1-1 (`StackBound.lean:28,156`):** Fix reach cap to match actual `2^22` (not `2^16`!) verified directly against the repo source & `PAPER.md`!
   - **P1-2 (`TxCoinFork.lean:187`):** Fix contract-call handling/modeling to match actual code accurately (zero omitted cases or overstated generality!).
   - **P1-3 (`VerifyAxioms.lean:5`):** Print `#print axioms` for **ALL public theorems** in the package (not just 35 headline theorems!), verifying `100%` of public theorems use `[]` axioms (`0` `propext`/`Classical.choice`/`Quot.sound`/`sorryAx`)!
   - **P2-1..5:** Close all `5/5 P2` findings from `BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md` cleanly and polish `lean/README.md` + `KINDELIA_PR_DRAFTS.md` with `apros` (`SOP-24`, zero internal IDs/host paths/license mentions).
   - Re-run `lake build` (`0` warnings), `#print axioms` (100% of public theorems `[]`), and `leanchecker --fresh` (`RC=0`) on ALL modules!
   - Push cleanly to `origin feat/lean4-consensus-laws` (return isolated clone to clean `main`).
3. **Hygiene & Receipt:**
   - Verify `audit-check --safety-scan` (incl. `--lean-audit` on PR3) `PASS` on both branches, `KINDELIA_PR_DRAFTS.md`, and receipt (`0` leaks, `0` internal IDs, `0` license mentions, `0` upstream files in `expedition/`).
   - Write receipt to `$HOME/Projects/expedition/scratch/KINDELIA_PR23_HOTFIX_R2_RECEIPT.md` (`sha256sum`, exact new fork commit SHAs for PR2 & PR3, closure table).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new PR2 & PR3 fork SHAs, `100%` public theorems `[]` + `leanchecker RC=0`, `apros` + `audit-check` PASS, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
