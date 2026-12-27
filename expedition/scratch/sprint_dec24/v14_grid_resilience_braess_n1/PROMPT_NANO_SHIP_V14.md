# Task: Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/`
- Contents: 24 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (25 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Base branch: `main`
- New branch: `study/grid-resilience-braess-n1`
- Target path inside repo: `studies/grid-resilience-braess-n1/`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14
   gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/repo -- --depth 1
   ```
2. Check out a new branch `study/grid-resilience-braess-n1` from `main`.
3. Copy all 25 files (preserving `lean/GridResilience/` subdirectory) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/` into `studies/grid-resilience-braess-n1/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/grid-resilience-braess-n1/`.
4. Inside `studies/grid-resilience-braess-n1/`, verify:
   - `sha256sum -c SHA256SUMS` -> **24/24 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `GRID_RESILIENCE_BRAESS_N1_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/grid-resilience-braess-n1 && git commit -m "Add exact grid resilience, Braess paradox, N-1 outage and inertia walls study"`) and push branch `study/grid-resilience-braess-n1` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - State the verified pure-mathematics and power-grid mechanics facts concisely:
     - 233 named `Init`-only Lean 4.37.1 theorems across 12 modules, built without warnings, passing fresh-kernel replay and independent `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only).
     - Exact-rational Python certificate checker and 3-mode replay parity: 5,966 exact checks across 18 certificate kinds, 33 accepted, 105 rejected with predicted faults, 25 malformed refused, covering all 94 kind-fault pairs (93 occurring alone), with Lean soundness proved for all 18 kinds.
     - Headline proved laws:
       1. Thomson, Rayleigh and Thermal Braess: lowering resistance or adding a line never raises total dissipation (`3 -> 14/5`), yet adding a line can overload an old line (`1 -> 6/5` past limit `11/10`) and shrink safe transfer capacity (`11/5 -> 11/6`), alongside Wardrop routing's exact `4/3` ceiling and four-node window `(2/3)(be-ga) < al d < 2(be-ga)`.
       2. N-1 outage `LODF`, bridges and cascading blackouts: `f_e + LODF f_l` uniquely solves both Kirchhoff laws; outage factors fail if and only if the line is a bridge; a safe five-bus grid with all pre-outage loads at most `2/3` of thermal limits suffers a deterministic three-round cascade into blackout after one outage.
       3. Kuramoto cut-set gap and negative-stiffness stability: the cut test is complete on trees but incomplete on meshes (a triangle at `9/5` has 10% spare on every cut yet no locked state), and a line with negative stiffness (`cos = -7/25`) on a triangle remains stable if and only if `0 < 1 + k R`.
       4. Virtual inertia versus droop: droop cannot replace inertia nor inertia droop (`P <= M R` and `P <= D W` both necessary and jointly sufficient); with an integrating governor, least inertia is `max(P/R, P^2/(k W^2))` with zero damping worst-case (`M = 8` passes, `M = 6` fails).
     - Honest scope and novelty accounting: classical ingredients marked N0, unified exact certificate interface and proofs marked N1, no N2 claim; DC, lossless and lumped assumptions explicitly noted.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/PR_BODY.md --dupes --strict` and fix any failure/warning until `0 failures, 0 warnings`.
8. Open the PR on `[REDACTED_SECRET:private_org_ref]` targeting `main`:
   ```bash
   gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/grid-resilience-braess-n1 --title "Add exact grid resilience, Braess paradox, N-1 outage and inertia walls study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/PR_BODY.md
   ```
9. Live read-back check: fetch the live PR body via `gh pr view <NUM> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14/PR_BODY_LIVE.md` and run `verify_apros_gate.py --dupes --strict` on it (`0 failures, 0 warnings`).
10. Wait for GitHub Actions / CI checks on the PR (`gh pr checks <NUM> --repo [REDACTED_SECRET:private_org_ref] --watch`) and record the exact status of every check.
11. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14` cleanly so no temp clone remains.
12. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/NANO_SHIP_V14_RECEIPT.md` containing:
    - PR URL & number
    - Head branch & commit SHA
    - Target folder & file count + `sha256sum -c SHA256SUMS` result (`24/24 OK`)
    - `verify_apros_gate.py` results (staged files + draft body + live read-back)
    - Live CI check table (every check name and conclusion)
    - Confirmation that `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14` was removed and source deliverable untouched.
