# Assignment: Kindelia PR3 R4 ~15-Line Final Polish (`0` P0, Close 3 String/Citation P1s + P2s)

## Context
- PR1 (`#332`) and PR2 (`#333`) LIVE on `kindelia/Kindelia` — DO NOT touch!
- PR3 (`feat/lean4-consensus-laws @ 7aa69e71...`) proofs are `0 P0`, `119/119 []`, `leanchecker 8/8 RC=0`!
- Isolated repo clone at `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` (`0` upstream files in `expedition/`, `0` license mentions!).
- Inputs (`<=120L` slices):
  - `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PR3_R3_DEC05.md` (`sha256: 4269dc82...`)
  - `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`SOP-24` mandatory!)

## Mandatory Closures (`3/3 P1` + clean `P2` line-number polishes — DO NOT touch theorems!)
1. **`P1-1`:** Replace `"119 public declarations"` with exact `"119 public theorems"` across `lean/README.md`, `VerifyAxioms.lean:5-6`, `KINDELIA_PR_DRAFTS.md`, and commit message!
2. **`P1-2`:** Fetch latest `upstream/main` (verify exact HEAD SHA, e.g. `034f4b09` or newer!), rebase `feat/lean4-consensus-laws` cleanly onto `upstream/main`, and verify every cited file:line in `DiffAt.lean`, `TxCoinFork.lean`, `StackBound.lean`, `lean/README.md`, and `KINDELIA_PR_DRAFTS.md` against THAT exact rebased `upstream/main` HEAD SHA (zero stale `9ea000c4` references!).
3. **`P1-3`:** Fix `TxCoinFork.lean:773` citation `exec.c:341` -> exact verified line (`exec.c:335`, `depth == 1`)!
4. **All quick `P2` line-number/wording items** from `AUDIT_KINDELIA_PR3_R3_DEC05.md` (`tx.bend:44`, `word.bend:486`, `reward_sum<2^64`, `sign_key`, `StackBound`/LAWS, `exec.c:340-342`, `Busy` cite, `DiffAt` note, `depth<=peak`, GMP, draft wording) — verify EVERY line number directly via `nl -ba` on the rebased `upstream/main` so ZERO line-number drifts remain!
5. **Verify & Force-Push Fork:**
   - Apply `apros` (`SOP-24`), `0` internal IDs, `0` host paths, `0` license mentions.
   - Re-verify `lake build` `19/19` (`0` warnings), `VerifyAxioms` **`119/119 []`**, `leanchecker --fresh` **`8/8 RC=0`**, `audit-check --safety-scan --lean-audit PASS`.
   - Force-push `origin feat/lean4-consensus-laws`, return clone to clean `main`, write receipt `$HOME/Projects/expedition/scratch/KINDELIA_PR3_HOTFIX_R4_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, rebased `upstream/main` SHA + new PR3 fork SHA, `3/3 P1` + `P2`s closed, `119/119 []` + `leanchecker 8/8 RC=0`, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
