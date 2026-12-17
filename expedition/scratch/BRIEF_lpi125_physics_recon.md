# BRIEF: EXP-PHYS-RECON-1 — Full Physics Repo Portal & Open-Wall Excavation (`Foundation-0`)

You are executing `EXP-PHYS-RECON-1` under **The Aletheia Method** (`SOP-9`, `SOP-16`, `SOP-18`, `SOP-19`, Law 1, Law 4, Law 5).

## Goal
Build the authoritative, ground-truth, file-and-line-verified map of our physics repositories under `Foundation-0` — centering on:
- `Foundation-0/continuum`
- `Foundation-0/gravity`
- `Foundation-0/fractals`
- `Foundation-0/physics0`
plus a concise sibling inventory of all other physics/geometry/historical-science repos under `Foundation-0` (`point-charges`, `incentre-lattices`, `bayt-al-hikma`, `silic0n`, `f0`, and any other physics repos listed by GitHub) and `aska-physical` (`works`, `fibral-rigidity`, etc.).

## Exclusive Write Scope
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/`
  - `PHYSICS_REPOS_EXACT_INVENTORY.md`
  - `OPEN_WALLS_CATALOG.json`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi125_physics_recon_receipt.txt` (<=25 lines)
- Temporary shallow clones ONLY in: `$HOME/.cache/aletheia-work/lpi125-physics-recon/` — **MUST `rm -rf` before exiting!**
- **Do NOT edit** `cartography/*`, `verification/AUDIT_LOG.md`, or any git repo outside the temp clone dir.

## Required Procedure (No Skimming — SOP-9 & Law 1!)
1. **Enumerate Orgs:**
   - Run `gh repo list Foundation-0 --limit 100 --json name,isPrivate,description,updatedAt,defaultBranchRef` and `gh repo list aska-physical --limit 50 --json name,isPrivate,description,updatedAt,defaultBranchRef`.
   - Identify every physics, mathematical-physics, geometry, materials/grid, or historical-science repo.
2. **Full-Branch, Open-PR & Issue Excavation (`SOP-9`) on the 4 Flagship Physics Repos (`continuum`, `gravity`, `fractals`, `physics0`):**
   - For each of the 4 repos:
     - List ALL remote branches (`git ls-remote --heads` or `gh api repos/Foundation-0/<repo>/branches --paginate`), noting every non-`main` branch and its commit delta vs `main`.
     - List ALL open PRs (`gh pr list -R Foundation-0/<repo> --state open --limit 50 --json number,title,headRefName,updatedAt,url`) and recent merged PRs (`--state merged --limit 25`).
     - List ALL open issues (`gh issue list -R Foundation-0/<repo> --state open --limit 50 --json number,title,url,updatedAt`), especially Breakthrough Trackers (`SOP-15`) and open problem statements.
     - Shallow-clone (`git clone --depth 5`) into `$HOME/.cache/aletheia-work/lpi125-physics-recon/<repo>` (and fetch any active unmerged non-`main` branches of interest).
3. **Extract Exact Proven Arsenal vs. Exact Open Walls:**
   - For each of `continuum`, `gravity`, `fractals`, `physics0` (and high-signal highlights from `point-charges`, `incentre-lattices`, `bayt-al-hikma`):
     - Inventory every major theorem/certificate/script/Lean module ALREADY proved or verified (with exact `file:line`, Lean status `0 sorry` vs `sorry`, exact-`Q` verifier status).
     - Inventory EVERY **explicit open conjecture, unsolved wall, `sorry`, sharpness gap, `PARTIAL`/`FALSIFIED`/blocked obstruction, dimension/parameter extension, or unbridged gap** — citing EXACT `repo`, `branch`, `file:line`, and verbatim governing equation/operator!
     - Strip labels (`Stage A -> B`, Law 5): tag each open wall with its bare mathematical operator class (e.g., Schur complement / Krein inertia / Dirichlet-to-Neumann, spectral positivity / Fejer-Riesz / Riesz simplex, discriminant caustic `det=0`, Burgers-Lagrange / quasimodular inversion, tropicalization / Newton polygon / valuation wall, hyperbolic monopole / Atiyah-Sutcliffe, Delsarte / LP dual cone, Cayley scattering `S=(Z-I)(Z+I)^-1`, fractal spectral zeta / resistance renormalization, etc.).
4. **Cross-Repo Interposition (`SOP-19` & `SOP-16`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` on the top extracted open walls of each of the 4 repos (save condensed matches in the report, noting any `Bayt al-Hikma` / `SOP-16` historical links!).
5. **Write Deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/PHYSICS_REPOS_EXACT_INVENTORY.md`:
     - Executive table of all `Foundation-0` physics repos (visibility, default branch, non-`main` branch count, open PRs, open issues, last update, core mathematical objects).
     - Deep per-repo sections for `continuum`, `gravity`, `fractals`, `physics0` (proven theorems, open PRs/branches, and numbered Open Walls `WALL-CONT-*`, `WALL-GRAV-*`, `WALL-FRAC-*`, `WALL-PHYS0-*` with exact `file:line`, verbatim equations, bare operator class, and difficulty/EV rating).
     - Sibling highlights (`point-charges`, `incentre-lattices`, `bayt-al-hikma`, `aska-physical/works`, `aska-physical/fibral-rigidity`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/OPEN_WALLS_CATALOG.json`:
     - Valid JSON array of all numbered open walls with fields: `wall_id`, `repo`, `branch`, `path`, `lines`, `title`, `verbatim_formula`, `bare_operator_class`, `current_status`, `candidate_math_sources`, `stage1_exact_test_idea`.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi125_physics_recon_receipt.txt` (<=25 lines): counts of repos/branches/open PRs/open walls per repo, top 8 highest-EV open walls (1 line each), JSON validation pass, `CLEANUP_OK=YES`.

## Hard Operational Constraints
- **ZERO** `lake build`, **ZERO** `leanchecker`, **ZERO** GPU/torch/heavy RAM jobs (`MemAvailable` is tight!). Only lightweight `gh`, `git clone --depth 5`, `rg`, `python3 -I -B`.
- **ZERO** `git push`, **ZERO** PRs/issues created or commented on.
- **ALWAYS** `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`, `0` bare `assert`s.
- **MANDATORY CLEANUP:** `rm -rf "$HOME/.cache/aletheia-work/lpi125-physics-recon"` before finishing and verify directory is gone (`CLEANUP_OK=YES`).
