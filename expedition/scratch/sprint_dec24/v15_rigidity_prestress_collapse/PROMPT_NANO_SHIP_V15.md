# Task: Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/`
- Contents: 34 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (35 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Base branch: `main`
- New branch: `study/rigidity-prestress-collapse`
- Target path inside repo: `studies/rigidity-prestress-collapse/`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15
   gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/repo -- --depth 1
   ```
2. Check out a new branch `study/rigidity-prestress-collapse` from `main`.
3. Copy all 35 files (preserving `lean/` and all subdirectories under `lean/`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/` into `studies/rigidity-prestress-collapse/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/rigidity-prestress-collapse/`.
4. Inside `studies/rigidity-prestress-collapse/`, verify:
   - `sha256sum -c SHA256SUMS` -> **34/34 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/rigidity-prestress-collapse && git commit -m "Add structural rigidity, prestress stability, buckling, and vertical collapse study"`) and push branch `study/rigidity-prestress-collapse` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - State the verified pure-mathematics and structural-mechanics facts concisely:
     - 543 named `Init`-only Lean 4.37.1 theorems across 22 modules, built without warnings, passing fresh-kernel replay and independent `#print axioms` audit (9 axiom-free; the remainder use only `propext`, `Classical.choice`, `Quot.sound`).
     - Exact-rational Python certificate checker and 3-mode replay parity: 142 test inputs (52 genuine accepted, 68 tampered rejected with identical fault lists from Python and the Lean kernel, 22 malformed inputs refused cleanly), zero bare asserts, byte-identical output across all three strict Python modes.
     - Headline proved theorems: Maxwell-Calladine index (`d V - E - d(d+1)/2`, double banana in space giving 0 count yet 1 flex and 1 self-stress); Bolker-Roth `K(3,3)` self-stress iff six joints lie on a conic (general position 0/0 vs unit circle 1/1); Connelly second-order prestress stability (`2, 2, -1`), exact sign-reversal destabilisation (`-2, -2, 1`), and global rigidity of the braced square; discrete Euler buckling (`k = 3, L = 2` critical load 3 for two links, 3/2 for three) and cusp potential (`4 a^3 > 27 b^2`, fold energy release `27/4`, snap jump `3`); exact zero-lateral-drift vertical collapse (`zero_drift_iff`, mirror cuts, one-sided support moment `>= M(g - a)d`, and exact least counter-cut = full mirror column).
     - Four common textbook phrasings proved false with counterexamples: `V'` is not monotone when `4 a^3 < 27 b^2` unless `a <= 0` (`a = 3, b = 4`); asymmetric release support drops to `M g / 4` on a uniform beam; symmetric cuts keep the centre line yet can expand footprint width from 2 to 4 unless loaded members are vertical; balanced horizontal forces and vertical moments fail without a level base.
     - Honest scope and attribution: point-mass and rigid-link models with exact discrete time steps (not a guide for physical demolition); classical structural theorems are marked N0, the library-free Lean formalisation and certificate format are marked N1, and no N2 claim is made.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/PR_BODY.md --dupes --strict` and fix until `0 failures, 0 warnings`.
8. Open the PR on `[REDACTED_SECRET:private_org_ref]`:
   ```bash
   gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/rigidity-prestress-collapse --title "Add structural rigidity, prestress stability, buckling, and vertical collapse study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/PR_BODY.md
   ```
9. Perform live read-back verification (`gh pr view <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/PR_BODY_LIVE.md`) and run `verify_apros_gate.py --dupes --strict` on the live body -> confirm `0 failures, 0 warnings`.
10. Poll `gh pr checks <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --watch` (or loop cleanly until all checks complete) and confirm ALL CI checks PASS.
11. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v15/` completely and verify source deliverable checksums remain `34/34 OK`.
12. Write a compact receipt (`<= 40 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/NANO_SHIP_V15_RECEIPT.md` containing: PR URL, PR number, commit SHA, branch name, file count, `SHA256SUMS` status, `apros` draft & live-body status, live CI table, and cleanup confirmation.
