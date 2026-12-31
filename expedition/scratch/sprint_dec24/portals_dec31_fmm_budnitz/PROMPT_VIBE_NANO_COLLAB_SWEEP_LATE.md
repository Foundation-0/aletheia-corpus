# Fresh Collaborator Portal Sweep (`1337isnot1337` & `0thernes`) — Repos, Branches, Open PRs & Convergence Map

Run a complete, fresh GitHub public-repo sweep (`isPrivate==false`) of BOTH collaborators `1337isnot1337` and `0thernes` using `gh api` (read-only! Do NOT open PRs or post comments!).

## Required Excavation Steps
1. For BOTH `1337isnot1337` and `0thernes`, list ALL public repos (`gh api users/<u >/repos --paginate`), sorted by `pushed_at` descending, recording repo name, `pushed_at`, description, default branch, stars, and license.
2. For the top active / recently pushed repos (especially anything pushed in Dec 2026, plus `solved-conjectures`, `3ap*`, `erdos*`, `math*`, `lean*`, `fmm*`, `shtuka*`, `hodge*`, `clock*`, `langlands*`, `optimization*`):
   - Enumerate ALL non-`main` branches and ALL open PRs (`gh api repos/<o>/<r>/branches`, `gh api repos/<o>/<r>/pulls?state=open`) + recent commits (`per_page=10`) + open issues (`per_page=10`).
   - Compare against our earlier Dec-31 sweep (check if any earlier `COLLAB_SWEEP*` or `1337*`/`0thernes*` files exist in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz` or `cartography/frontier_portals.md`) to highlight **WHAT IS NEW**!
3. Extract exact bare-operator convergence seams with our active workstreams:
   - Folded-seam 3-AP / Erdős #142 (our new certified `C <= 2.504481` in `Foundation-0/math0#566` and `C < 2.50327` `H=17/60` super-record!),
   - Witt-carry / mod-4 FMM / AlphaTensor `<4,4,5>` R63 / ternary `L_3` thresholds,
   - Hodge & Grothendieck motives / Witt-carry obstructions / Langlands `ShtukaCondition` ↔ `ShtukaOf`,
   - Metallic clocks / higher-degree recurrences, Erdős #361, Conway-99 / Fuglede, CMI / Dales–Żelazko, SKI conservation cube, Equilibrium/Observer physics, and Avian/Loxo-Rel/Graph-det-layer inference.
4. Save the full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/COLLAB_SWEEP_1337_0THERNES_DEC31_LATE.md` and a <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/COLLAB_SWEEP_LATE_RECEIPT.md`.
