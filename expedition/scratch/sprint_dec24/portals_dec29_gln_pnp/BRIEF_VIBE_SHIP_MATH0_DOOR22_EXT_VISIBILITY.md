# Ship Door 22 (`ShtukaExtVisibility`, 131 Pure-`Init` Lean 4.37.1 Theorems) to `Foundation-0/math0` as a Public PR (`SOP-11b`)

**Model/Role:** Non-frontier packaging & PR shipping (`vibe mistral-5-0-flash`).
**Disk Hygiene:** ZERO `git clone`! Use a lightweight `git worktree add` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` (or verify exact local path of `Foundation-0/math0` first via `git -C ... remote -v`) on a new branch `feat/shtuka-ext-visibility-pure-init` off fresh `origin/main`, and REMOVE the temporary worktree cleanly (`git worktree remove --force ...`) after `git push` + `gh pr create`!

## Source Files to Copy Into `studies/shtuka-ext-visibility/`
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door22_ext_visibility_lean/`
Copy ONLY clean source/config/receipt files (NO `.lake/`, NO `*.log`!):
- `lean-toolchain`
- `lakefile.toml`
- `lake-manifest.json`
- `ShtukaExtVisibility.lean`
- `AxiomAudit.lean`
- `ShtukaExtVisibility/ParabolicOneBit.lean`
- `ShtukaExtVisibility/BruhatTitsApex.lean`
- `ShtukaExtVisibility/BiextensionSector.lean`
- `ShtukaExtVisibility/KempfNessInversion.lean`
- `ShtukaExtVisibility/DerivedShtukaModels.lean`
- `verify.py`
- Write a crisp public `README.md` (Raz's voice — MUST pass `apros` gate!).

## Mandatory Verification Gates (Before Push!)
1. **Clean Lean Build & Fresh Kernel Replay:**
   - Inside `studies/shtuka-ext-visibility/`: run `lake build` (`RC=0`, zero warnings!) AND `lake env "$HOME/.local/bin/leanchecker" --fresh` on all 7 targets (`ShtukaExtVisibility.ParabolicOneBit`, `ShtukaExtVisibility.BruhatTitsApex`, `ShtukaExtVisibility.BiextensionSector`, `ShtukaExtVisibility.KempfNessInversion`, `ShtukaExtVisibility.DerivedShtukaModels`, `ShtukaExtVisibility`, `AxiomAudit` — ALL `7/7 RC=0`!).
   - Confirm `0` `sorry`, `0` custom axioms, `0` `/home/` host paths, `0` internal IDs (`Door 22`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`) in any committed file or PR body!
2. **Mandatory `apros` External Writing Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Draft `studies/shtuka-ext-visibility/README.md` AND the PR body in clean technical prose (zero em dashes `—`, zero internal IDs, zero `/home/` paths, British/clean style, honest Law 4 scope).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `README.md` and the PR body file -> MUST return `0/0 PASS`!
3. **Push & Open PR:**
   - Push `feat/shtuka-ext-visibility-pure-init` to `origin` (`Foundation-0/math0`) and run `gh pr create --repo Foundation-0/math0 --base main --head feat/shtuka-ext-visibility-pure-init ...` (run `git push` and `gh pr create` cleanly!).
   - Remove the temporary worktree cleanly after opening the PR.
4. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/MATH0_DOOR22_EXT_VISIBILITY_PR_SHIPPED_RECEIPT.md` with exact PR URL, commit SHA, `lake build` + `7/7 leanchecker --fresh RC=0`, `apros` gate `0/0 PASS`, and worktree cleanup receipt.
