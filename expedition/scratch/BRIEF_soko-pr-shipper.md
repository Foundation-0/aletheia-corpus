# Brief: soko-pr-shipper

Role: Shipper executing blinded-PASS public PRs on PI's repo `ahrazzle/soko` (PI-approved: "yes please do open PRs on ahrazzle/soko where appropriate") + fixing the 2 tiny P1 items locally on PR 3 (`pr/rescue-confident-euler`, DO NOT push PR 3 yet!).

## Mandatory Profiles & Context
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
- Read `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` (`sha256:bfaa5cf6...`) and `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PRS_R1_DEC05.md` (`sha256:1cfa135a...`).
- Working repo: `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`ahrazzle/soko`, `isPrivate: false`).
- Remember standalone `git -C ... push` and `gh ...` commands (`BypassSandbox` hygiene: zero `&&`/`;`/`||`/`$(...)` chained on unsandboxed push/gh commands!).

## Tasks
1. **Ship Blinded-PASS PR 1 (`pr/hygiene-guards-license @ e27a5101`, CLEAR `0|0|2`):**
   - Verify branch SHA `== e27a5101`, `dirty=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`.
   - Push `pr/hygiene-guards-license` to `origin` (`ahrazzle/soko`).
   - Open PR against `main` using the exact blinded-PASS `apros` title & body from `SOKO_PR_PACKAGE.md` (`0` internal IDs/host paths/secrets). Record exact PR number & URL!
2. **Ship Blinded-PASS PR 2 (`pr/formal-lean4-packed24-flowcut @ 5f730cb9`, CLEAR `0|0|4`):**
   - Verify branch SHA `== 5f730cb9`, `dirty=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`.
   - Push `pr/formal-lean4-packed24-flowcut` to `origin` (`ahrazzle/soko`).
   - Open PR against `main` using the exact blinded-PASS `apros` title & body from `SOKO_PR_PACKAGE.md` (`0` internal IDs/host paths/secrets). Record exact PR number & URL!
3. **Post Blinded-PASS `apros` Review Comment on Open PR `#64` (CLEAR `0|0|5`):**
   - Use the exact blinded-PASS review comment text from `SOKO_PR_PACKAGE.md` (`:185-188`, `0` leaked paths/internal IDs; polish any 4-backtick fence cleanly if noted in `AUDIT_SOKO_PRS_R1_DEC05.md`).
   - Post via `gh pr comment 64 --repo ahrazzle/soko --body-file ...`. Record exact comment URL!
4. **Close the 2 P1 Fixes Locally on PR 3 (`pr/rescue-confident-euler`, DO NOT PUSH PR 3 YET!):**
   - Check `AUDIT_SOKO_PRS_R1_DEC05.md` exact details for:
     - `plan.py:3,67-79` silent `'P~F'` fallthrough
     - `receipts_analysis.py:26` Py3.10 f-string `SyntaxError`
   - Fix both cleanly on local branch `pr/rescue-confident-euler`, add regression assertions (no bare `assert`!), run `3x -I -B`, `-I -O -B`, `-I -B -W error` + `audit-check --safety-scan`, and commit locally (`0` push on PR 3!).
5. **Update Receipt & Queue:**
   - Update `ahrazzle/soko` rows in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with live PR URLs & PR `#64` comment URL.
   - Write receipt to `$HOME/Projects/expedition/scratch/SOKO_PRS_OPENED_RECEIPT.md`.

## Constraints
- DO NOT merge any PRs; DO NOT push `pr/rescue-confident-euler` yet (needs quick R2 check after 2 P1 fixes).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with live PR 1 URL, PR 2 URL, PR `#64` comment URL, new PR 3 local SHA, receipt path + SHA-256) + `swarm_wait`.
