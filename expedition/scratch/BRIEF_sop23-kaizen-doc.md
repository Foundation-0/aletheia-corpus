# Brief: sop23-kaizen-doc

Role: Aletheia SOP-23 upgrade specialist + cross-codebase PR opportunity auditor.

## PI Directive
"yes please do open PRs on ahrazzle/soko where appropriate. aletheia sop should be to always do so, never let potential fixes/improvements go undocumented when interacting with codebases, whether ours (like soko) or others' (like kindelia)"

## Tasks
1. **Upgrade SOP-23 (`CS-32`) in Aletheia Plugin:**
   - Locate plugin files under `$HOME/.gemini/config/plugins/aletheia-research/` (`rules/AGENTS.md`, `skills/aletheia-research/SKILL.md`, `skills/aletheia-research/QUICK_REFERENCE.md`, and relevant `profiles/*.md`).
   - Strengthen Rule 23 (`SOP-23` / `CS-32`) from optional reciprocal contribution to a **mandatory Zero-Drop Codebase Contribution & Documentation rule**:
     - Whenever interacting with ANY codebase — whether our own (`ahrazzle/soko`, `Foundation-0/*`, `Moissanite-Labs/*`) OR external public repos (`kindelia`, `lean-stochastic-thermodynamics`, paper repos, etc.) — NEVER leave discovered bugs, vacuity catches, guard fixes, hygiene leaks, or verified proof/perf improvements undocumented.
     - Always log them immediately in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` and stage/open clean PRs or issues (respecting `CONTRIBUTING.md`, license, `isPrivate==false`, blinded `SOP-11` PASS, `apros` `SOP-24`, zero internal IDs/host paths/secrets, and PI sign-off where required for 3rd-party external submits).
   - **CRITICAL BYTE BUDGET:** `AGENTS.md` is currently `23,847 B` and MUST remain STRICTLY `< 24,000 B` (target `<= 23,950 B`)! Tighten wording cleanly rather than exceeding `24,000 B`. Put full checklist detail in `SKILL.md` & `QUICK_REFERENCE.md`.
   - Back up touched plugin files before editing, then validate with:
     - `agy plugin validate --strict` (on `$HOME/.gemini/config/plugins/aletheia-research`)
     - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan` on each modified file
     - Confirm `stat -c%s AGENTS.md < 24000` and zero `unix_home_path` leaks.
2. **Build `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (Zero-Drop Codebase Audit):**
   - Scan `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and `$HOME/Projects/expedition/scratch/` for EVERY external and internal codebase we interacted with across this expedition, explicitly including:
     - **`kindelia`** (search `frontier_portals.md`, `AUDIT_LOG.md`, `studies/`, `scratch/`, and `$HOME/Projects/` for every Kindelia/HVM/Bend finding/fix!)
     - **`ahrazzle/soko`**
     - **`lean-stochastic-thermodynamics`** (`GAP.md` `G1..G8` from Wave-A `RP-1`)
     - **`FloofCat/fragile-edits`**, **`HappyFox001/CleanJepa`**, **`soketlabs/EKA-1`**, and any other public repos with un-submitted fixes, vacuity catches, or formalizations.
   - For each repo, record: repo URL, `isPrivate` / license, exact verified finding/fix, current status (`STAGED` / `READY_TO_STAGE` / `SUBMITTED` / `NEEDS_VERIFICATION`), and next concrete action.
   - Append a concise Kaizen card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.

## Constraints
- Do NOT open any GitHub PRs or issues directly in this worker (documentation + plugin upgrade + queue creation only).
- Stay `<350K` context (`rg -n`, `<=120L` slices, never read full `AUDIT_LOG.md`).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with `AGENTS.md` byte size, validation RC, `UPSTREAM_PR_QUEUE.md` path + SHA-256 + repo count) + `swarm_wait`.
