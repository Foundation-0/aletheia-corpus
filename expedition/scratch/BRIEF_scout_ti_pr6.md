# Brief: `scout-ti-pr6` — Excavate & Steelman `Moissanite-Labs/transverse-interp` PR `#6` (+ Open PRs / Qualia PR Pulse)

## Mandate
The PI flagged **`Moissanite-Labs/transverse-interp` PR `#6`** as containing valuable work-in-progress discussion gleaned from a peer, with accompanying Lean files being worked on!
Treat PR `#6` as a live Aletheia portal (`Laws 1–5`, `SOP-9`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`) — **READ-ONLY inspection ONLY** (do NOT comment on, review, edit, merge, or push to PR `#6`, and strictly NEVER touch Issue `#2`!).

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **READ-ONLY on GitHub (`0` comments, `0` pushes, `0` merges, `0` edits to `Moissanite-Labs/transverse-interp` or `Foundation-0/bayt-al-hikma`)!**
- **Verify `isPrivate == false`** on `Moissanite-Labs/transverse-interp` (and `Foundation-0/bayt-al-hikma`).
- **Standalone `gh` commands** (never chain with `&&`/`;`/`||`/`$(...)`).
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`.
- **ZERO private/internal IDs or `[REDACTED_EXCLUDED:peer_doc]` cross-contamination**; verify attribution/license cleanly.

## Exact Steps
1. **Inspect `Moissanite-Labs/transverse-interp` PR `#6` in FULL (plus quick pulse on ALL open PRs on `transverse-interp` & `bayt-al-hikma`):**
   - Check `gh pr list --repo Moissanite-Labs/transverse-interp --state open --json number,title,author,headRefName,updatedAt,isDraft,mergeable` (and same for `Foundation-0/bayt-al-hikma` to see if Qualia already opened PRs for Issues `#25`, `#3`, `#4`!).
   - Read FULL description, comments, review comments, commit list, and ALL changed/added files (especially `.lean` files!) in **`Moissanite-Labs/transverse-interp` PR `#6`** via `gh pr view 6 --repo Moissanite-Labs/transverse-interp --comments` and `gh pr diff 6 --repo Moissanite-Labs/transverse-interp` (saving large diffs to `/tmp` or reading cleanly in slices).
2. **Aletheia Steelman & Adversarial Tomography (`Laws 1, 2, 3, 5`):**
   - Extract the core mathematical hypotheses, operators, and peer-gleaned insights in PR `#6`!
   - **Steelman FIRST (Law 2):** What is the strongest exact-operator theorem or empirical prediction hiding inside PR `#6`'s WIP discussion & Lean files?
   - **Verify Accompanying Lean Files (Law 3):** If PR `#6` already contains `.lean` code, test-compile it cleanly in an isolated scratch copy (`$HOME/.cache/aletheia-snaps/ti_pr6_check/`, deleted afterward!) with local Lean 4.36.0 (`lake build` / `lean` + axiom check: `0` `sorryAx`/`Classical.choice`, `<= [propext, Quot.sound]`, vacuity check) — OR if Lean files are still WIP/drafted in prose, draft exact candidate Pure-`Init` Lean 4.36.0 theorem signatures we can offer to help verify!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical Interposition (`SOP-16`) & Forward Unlocks (`SOP-22`):**
   - Strip domain nouns to raw mathematical invariants and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "transverse-interp PR #6" --text "<domain-stripped primitives>" --json`
   - Cross-check directly against ALL `9/9` sealed arms of `Moissanite-Labs/transverse-interp`, **`wc-spec` (`P4` Gauge-Whitened LoRA / `W_white` / `L15` Henrici / `R_lex`)**, **`SiliQuant`/`Weft`**, and **`Bayt al-Ḥikma` (`SOP-16`)**!
   - Identify concrete `EXP-TI-PR6-*` falsifiable experiments (with controls/kill gates) and concrete Lean/formalization assistance we can provide once the user gives the green light!
4. **Write Receipt, Audit & Clean Handoff (`SOP-17`):**
   - Write full analysis + exact PR pulse (including any Qualia PRs found on `transverse-interp` / `bayt-al-hikma`) to `$HOME/Projects/expedition/scratch/TI_PR6_EXCAVATION.md`.
   - Delete any temp check dir under `$HOME/.cache/aletheia-snaps/ti_pr6_check/`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/TI_PR6_EXCAVATION.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with PR `#6` core insights, Lean verification status, exact links to our 9 arms / `wc-spec` / paper, any Qualia PR pulse, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
