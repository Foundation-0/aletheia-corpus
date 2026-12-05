# Assignment: Kindelia PR3 R3 Surgical Citation/README Fix (`$0.00`, Proofs Already `0|0`!)

## Context
- PR1 (`#332`) and PR2 (`#333`) are BOTH LIVE on `kindelia/Kindelia` — DO NOT touch them!
- PR3 (`feat/lean4-consensus-laws @ 1a324f581c58188198ed44e9112341e80ddb3e73`) proofs are ALREADY **`0 P0 | 0 P1`** (`119/119 []` axioms, `leanchecker --fresh 8/8 RC=0`)!
- Isolated repo clone is cleanly on `main` at `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` (**0 upstream files in `expedition/`, 0 license mentions!**).
- Inputs (`<=120L` slices):
  - `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PRS_R2_DEC05.md` (`sha256: 56ebcd5e...`)
  - `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R2_CRITIQUES.md`
  - `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`SOP-24` mandatory!)

## Mandatory Surgical Closures (`2/2 P1` + clean P2s — DO NOT open upstream PR yet, push to fork `ahrazzle/Kindelia`!)
1. **`P1-1` (`DiffAt.lean:6,16-18,43-44`, `lean/README.md:11`, PR3 draft & commit msg):**
   - Fix inaccurate citation of `clang/block.c:89-103` for `diffQ` and remove any wording calling `main` "pre-fix" (PR `#332` is still OPEN, not merged!). Cite exact lines in `bend/` and `clang/block.c` accurately as current `main` (`9ea000c4`), noting clearly how `diff_at` relates to current `main` without assuming `#332` is merged!
2. **`P1-2` (`lean/README.md:3`, PR3 draft `:85`):**
   - Remove the inaccurate attribution of a "single typechecker" rationale to `PAPER.md` (§1.4 / §5 only plan Bend+Lean proofs and note they aren't built yet). State accurately what `PAPER.md` §1.4/§5 actually say!
3. **Relevant `P2`s:** Clean up any quick doc/comment `P2`s from `BLIND_AUDIT_KINDELIA_PRS_R2_CRITIQUES.md` without risking proof regressions.
4. **Verify & Push to Fork:**
   - Apply `apros` (`SOP-24`) to `lean/README.md` & PR3 section of `KINDELIA_PR_DRAFTS.md` (`0` internal IDs, `0` host paths, `0` license mentions!).
   - Re-verify `lake build` (`0` warnings), `VerifyAxioms` (**`119/119` (`100%`) `[]` axioms**), `leanchecker --fresh` (**`8/8 RC=0`**), and `audit-check --safety-scan --lean-audit PASS`.
   - Force-push cleanly to `origin feat/lean4-consensus-laws` (return local clone to clean `main`).
   - Write receipt to `$HOME/Projects/expedition/scratch/KINDELIA_PR3_HOTFIX_R3_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new PR3 fork SHA, `2/2 P1` closed, `119/119 []` + `leanchecker 8/8 RC=0`, `apros` + `audit-check PASS`, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
