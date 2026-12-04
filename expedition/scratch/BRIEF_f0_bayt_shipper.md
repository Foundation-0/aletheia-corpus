# Mission: `f0-bayt-shipper` — Promote Blinded-Passed (`20/20 PASS`) `2 -> 0` Choice Fix + `107`-Theorem Zero-Axiom `C1+C2` Package to `Foundation-0/bayt-al-hikma`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **Public-Repo PR Discipline (`SOP-14` / `SOP-15`):**
  - Check `gh repo view Foundation-0/bayt-al-hikma --json isPrivate,defaultBranchRef,url` (standalone `gh` command!).
  - Check `gh api repos/Foundation-0/bayt-al-hikma/code-scanning/default-setup --jq .state 2>/dev/null` before touching any workflow files (do NOT touch CI workflows unless needed).
  - **Zero Internal IDs & Zero Leaks:** Strip ANY internal IDs (`EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `#61xx`), auditor model/CLI names, and host paths (`unix_home_path`)! Pure Law-4 scientific prose only.
  - **Branch & PR:** Push to a clean feature branch `feat/pure-init-choice-zero-and-c1-c2` and open a clean PR on `Foundation-0/bayt-al-hikma` (so CI runs cleanly before merge!).
  - **Standalone Unsandboxed Commands (`SOP-20`):** Run `git -C <dir> push ...` and `gh ...` as standalone commands (no `&&`/`;`/`||`/`$(...)`).

## Execution Steps
1. Locate local `Foundation-0/bayt-al-hikma` clone (or clone into `$HOME/Projects/bayt-al-hikma` if needed), inspect open branches/PRs (`SOP-9`), checkout clean branch `feat/pure-init-choice-zero-and-c1-c2` from `origin/main` (`a66b43d1f897` or HEAD).
2. Apply the verified staged Choice-elimination & `VerifyAxioms.lean` patch from `$HOME/Projects/expedition/studies/f0_bayt_c1_unify/` (`Topic2ValveKhipu.lean:132` `2 -> 0` private `Classical.choice` leaks + missing `VerifyAxioms.lean` across `3/4` packages!).
3. Add the clean, blinded-passed `107/107` literal-`[]` zero-axiom `C1+C2` Lean 4.36.0 package + exact-$\mathbb{Z}$ oracle (`studies/f0_bayt_c1_unify/`, clean external `README.md`, zero `__pycache__`/`.lake` artifacts, zero internal IDs/host paths) into an appropriate directory matching `bayt-al-hikma`'s layout (e.g. `studies/c1_c2_hurwitz_tusi/` or `lean/c1_c2_hurwitz_tusi/`).
4. Re-verify EVERYTHING inside the `bayt-al-hikma` working tree:
   - ALL `4/4` existing packages + new `C1+C2` package: `lake build -R`, `VerifyAxioms -DwarningAsError`, `leanchecker --fresh RC=0`, **`0` `Classical.choice` across all `1,137+` existing decls + `107/107` literal `[]` new theorems!**
   - `3x -I -B` bit-identical oracle + test run (`0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <new_and_changed_paths> --safety-scan --lean-audit --include-host-hygiene` (exit 0, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`, `0` secrets/host paths).
5. Commit cleanly, push standalone `git -C ... push -u origin feat/pure-init-choice-zero-and-c1-c2`, open clean PR on `Foundation-0/bayt-al-hikma`, and comment on `bayt-al-hikma`'s open Breakthrough Tracker issue if one exists (`SOP-15`, standalone `gh`).
6. Write receipt to `$HOME/Projects/expedition/scratch/PR_BAYT_C1_C2_RECEIPT.md`.
7. Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, PR URL + SHA + `4/4` pkg `leanchecker RC=0` + `2->0` Choice + `107` zero-axiom thms + `audit-check 0`) + `swarm_wait(since=<head>)` in the same final turn!
