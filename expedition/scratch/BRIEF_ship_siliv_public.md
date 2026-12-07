# Brief: `ship-siliv-public` — Push Clean 1-Commit `main` & Flip `Moissanite-Labs/sili-vertical` LIVE PUBLIC (`isPrivate: false`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`).

## Authorization & Blinded Clearance
- PI explicitly approved flipping `Moissanite-Labs/sili-vertical` public (`isPrivate: false`).
- `council-siliv-pub-r2` (`#6734`, `verification/reports/AUDIT_SILI_VERTICAL_PUB_R2_DEC05.md`, `sha256:506d327d...`) certified `release/public-clean @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` + `scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (`2811e3a2`) **`CLEAR_FOR_PUBLIC_FLIP (P0: 0 | P1: 0 | P2: 6)`** (`SNAP_GONE=1`).

## Strict Execution Steps (`$0`)
1. **Verify Pre-Flip Integrity:**
   - Confirm backup bundle `$HOME/Projects/expedition/scratch/sili_vertical_prepub_backup.bundle` exists & passes `git bundle verify`.
   - Confirm `git -C $HOME/Projects/expedition/repos/sili-vertical rev-parse release/public-clean` == `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` (`1` commit, `0` parents, `24` files).
   - Check ALL remote branches, tags, PRs, and Issue `#1` (including any comments on Issue `#1`!) on `Moissanite-Labs/sili-vertical` via `gh` so ZERO internal history/branches/tags/comments remain visible when flipped public!
2. **Sanitize Remote Git History & Issues BEFORE Flip:**
   - Push `release/public-clean:refs/heads/main` cleanly (`git -C $HOME/Projects/expedition/repos/sili-vertical push --force origin release/public-clean:main` — standalone command, `0` chained `&&`!).
   - Delete remote internal branch `feat/track2b-v5-adapters` (and any other non-`main` branches/tags if present!) via standalone `git -C ... push origin --delete feat/track2b-v5-adapters`.
   - Update local `main` to `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` cleanly.
   - Read `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (`2811e3a2`) and update GitHub repo description + Issue `#1` title/body cleanly; inspect Issue `#1` comments and delete/sanitize any old internal-ID comment so ZERO internal IDs (`#6463`, `EXP-*`, `Track *`, etc.) exist on GitHub before flipping!
3. **Flip Public & Verify Live State:**
   - Flip `Moissanite-Labs/sili-vertical` public via standalone `gh repo edit Moissanite-Labs/sili-vertical --visibility public --accept-visibility-change-consequences`.
   - Verify live public state via `gh repo view Moissanite-Labs/sili-vertical --json url,isPrivate,description,defaultBranchRef` + `gh api repos/Moissanite-Labs/sili-vertical/branches` (ONLY `main @ 6cc10d20`!) + `gh issue view 1 -R Moissanite-Labs/sili-vertical` (clean `apros` text, `0` internal IDs!) + check `gh api repos/Moissanite-Labs/sili-vertical/code-scanning/default-setup --jq .state 2>/dev/null`.
4. **Receipt & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_LIVE_RECEIPT.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the receipt.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with live URL, `isPrivate: false`, `main` SHA, Issue `#1` check, and receipt SHA-256 + `swarm_wait`.
