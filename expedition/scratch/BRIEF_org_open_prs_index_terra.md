# Mission: Fast Org-Wide Open-PR & Non-Main Branch Index for Erdős Convergence (`SOP-9`, `gpt-6.1-terra`)

## Org Scope (Exact PI Directive)
- **DEEP (all repos + ALL open PRs + non-`main` branches, prioritize lattice/optimization/math/physics/quantization):**
  1. `Foundation-0` (special spotlight on `incentre-lattices`, `math0`, `point-charges`, `continuum`, `fractals`, `gravity`, `physics0`, `quotient-lp`, `gfq-codes`, `rigid-realizations`, `bayt-al-hikma`, and any other active repos with open PRs!)
  2. `Moissanite-Labs` (special spotlight on `siliquant`, `transverse-interp`, and ALL lattice/quantization/spherical/packing/optimization repos + open PRs!)
- **POTENTIAL (all repos + open PRs + non-`main` branches):**
  3. `aska-physical`
- **QUICK CHECK ONLY:**
  4. `Proven-Commons` (list repos + open PRs only)
- **SKIP COMPLETELY:** `[REDACTED_SECRET:private_org_ref]`, `siliconcordat`.

## Constraints
- `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `THIRD_PARTY_PRS=0`, `SPEND_USD=0`, `WEIGHTS=0`.
- Write ONLY to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/OUR_ORGS_OPEN_PRS_INDEX.{json,md}` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/org_open_prs_index_receipt.txt` (zero edits to any tracked ledger/portal files so zero races with concurrent workers!).
- Use fast GitHub Search API (`gh api` / `gh search prs --owner <org> --state open --limit 100` or GraphQL/REST pagination via `gh api`) rather than cloning repos! Be sure to paginate completely for `Foundation-0`, `Moissanite-Labs`, `aska-physical`, and `Proven-Commons` so ZERO open PRs are missed!

## Procedure
1. Enumerate ALL **open PRs** across `Foundation-0`, `Moissanite-Labs`, `aska-physical`, and `Proven-Commons` (using `gh api graphql` or paginated `gh api` search/repo queries — verify total open PR counts per org!).
2. For `Foundation-0/incentre-lattices`, `Foundation-0/point-charges`, `Foundation-0/math0`, `Moissanite-Labs/siliquant`, and any `Moissanite-Labs` / `aska-physical` repo with lattice/sphere/packing/covering/quantization/optimization/spectral keywords:
   - Also list non-`main` branches (excluding dependabot/renovate) and capture PR titles, numbers, URLs, head branches, updated dates, and first ~300 chars of PR body/summary for every open PR!
3. Highlight a dedicated **`LATTICE & OPTIMIZATION SPOTLIGHT`** section at the top of `OUR_ORGS_OPEN_PRS_INDEX.md` collecting:
   - ALL open PRs & non-`main` branches in `Foundation-0/incentre-lattices`,
   - ALL lattice/SphereMap/Voronoï/E8/Leech/covering/packing/FWHT/PC-WSC/optimization open PRs in `Moissanite-Labs/*` (especially `siliquant` + siblings),
   - ALL geometry/lattice/spectral/materials/grid/optimization open PRs in `aska-physical/*`,
   - ALL open PRs in `Foundation-0/{math0, point-charges, continuum, fractals, gravity, physics0, gfq-codes, quotient-lp, rigid-realizations, bayt-al-hikma}`,
   - Quick summary of `Proven-Commons` open PRs (if any).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/OUR_ORGS_OPEN_PRS_INDEX.json` (full structured data),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/OUR_ORGS_OPEN_PRS_INDEX.md` (clean compact reference `<= 600` lines for `erdos-converge` and `gpt-6.3-astra`),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/org_open_prs_index_receipt.txt` (`<= 18` lines: org counts, total open PRs, `incentre-lattices` PR/branch count, `Moissanite-Labs` lattice-opt PR count, `aska-physical` PR count, `Proven-Commons` PR count, file paths, `HYGIENE=PASS`, `PYCACHE=0`).
