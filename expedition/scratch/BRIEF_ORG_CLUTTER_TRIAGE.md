# Worker Brief: Org Repo-Clutter Remediation (`Foundation-0/f0#79`, `Moissanite-Labs/silistack#10`, `aska-physical/dock#11`)

## Mission
A peer just filed three org-wide governance/clutter issues addressing the recent wave of repositories across all three of our public organizations:
1. `Foundation-0/f0#79`
2. `Moissanite-Labs/silistack#10`
3. `aska-physical/dock#11`

You must inspect all three issues (including ALL comments, referenced PRs/repos, and org hub READMEs/catalogs), execute every **safe, non-destructive** remediation action immediately, and compile a crystal-clear **destructive-action decision table** for any action requiring PI sign-off (such as archiving, transferring, or deleting any repository).

## Step-by-Step Procedure
1. **Read all 3 issues in full** via `gh issue view` (`--comments`):
   - `gh issue view 79 --repo Foundation-0/f0 --comments`
   - `gh issue view 10 --repo Moissanite-Labs/silistack --comments`
   - `gh issue view 11 --repo aska-physical/dock --comments`
   Also check recent org repo lists (`gh repo list <org> --limit 100 --json name,isArchived,isPrivate,description,pushedAt`) so your inventory matches ground truth 100%.
2. **Classify every requested item into:**
   - **Class 1 (Safe / Non-Destructive — EXECUTE NOW):**
     - Updating org hub registries/catalogs/READMEs/navigation tables (`Foundation-0/f0`, `Moissanite-Labs/silistack`, `aska-physical/dock`) via clean PRs (never pushing directly to protected `main`!).
     - Merging/folding duplicate or micro-scope work via PR into canonical parent repos if explicitly requested and non-destructive.
     - Tightening Aletheia's repo-creation guardrails if the issues flag sprawl from agentic repo creation (keep `AGENTS.md < 24,000 B` if touched; better yet, document exact policy proposal in the receipt if `AGENTS.md` is near the 24,000 B ceiling!).
     - Posting a clear, concrete, `apros`-compliant acknowledgement & remediation progress comment on each of the 3 issues (`f0#79`, `silistack#10`, `dock#11`) linking any PRs opened and clearly stating which archive/transfer/delete actions are staged awaiting maintainer sign-off.
   - **Class 2 (Destructive / Admin — DO NOT EXECUTE WITHOUT PI SIGN-OFF!):**
     - Deleting ANY repository (`gh repo delete`) -> STRICTLY FORBIDDEN without explicit PI sign-off!
     - Archiving or transferring ANY repository (`gh repo archive`, repo transfer, making private/public) -> STAGE exact commands & zero-data-loss verification checklist (confirming every commit/proof/PR is preserved in canonical parent repo first!) in the receipt and ask PI to sign off.
     - Closing peer issues prematurely -> Do NOT close `f0#79`, `silistack#10`, or `dock#11` until the peer/PI confirms complete resolution!
3. **External Writing & Hygiene Gate (MANDATORY):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before posting ANY GitHub PR or issue comment.
   - Zero internal tracking IDs (`B36`, `LPI-*`, `SOP-*`, `K-12`, `#7702`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero mention of private repos (`[REDACTED_SECRET:private_org_ref]`, private `pc-wsc`, private HALO repos) in public org issues or PRs!
   - Verify any temp clone/worktree created under `/tmp` or `[REDACTED_SECRET:unix_home_path]/Projects/` is cleaned up before finishing (`git status` clean).
4. **Deliverables:**
   - Write full audit + action summary + Class-2 destructive sign-off checklist to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ORG_CLUTTER_TRIAGE_DEC12.md` (`<= 80` lines, exact URLs, SHAs, exact proposed archive/merge/transfer table).
   - Post a compact `[done]` (`<= 8L`, `<= 1,500 B`) on the swarm board with receipt path, PR URLs, issue comment URLs, and concise list of Class-2 items needing PI sign-off, then call `swarm_wait` in the same turn (0 `tool_calls=[]`).
