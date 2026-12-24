VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: Publish exactly TWO clean, condensed, apros-authored PRs greenlit by PI: (1) ONE single condensed PR to 1337isnot1337/solved-conjectures combining all verified Frontier-4 open-problem contributions without duplicating #1668, and (2) ONE single condensed PR to Foundation-0/point-charges containing the N2-candidate 4-body Coulomb shape/inertia and sharp Maxwell-11 perturbation theorems.
WHY_FRONTIER_ULTRA: Condensing four independent mathematical branches cleanly without merge conflicts, verifying all test/replay/site checks pass on the unified tree, and writing publication-grade apros prose under SOP-23/SOP-24.
ANTI_ROTE_CONFIRMATION: Zero standalone textbook cert repos and zero rote Lean codification; publishing genuinely novel Frontier-4 mathematical discoveries and repairs.

# Brief: Condensed Frontier-4 PR Publisher (`frontier4-pr-publisher`)

Load worker profile `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`, mandatory for ALL external GitHub prose!).

## PI Mandate (Explicitly Greenlit with Single-PR Condensing Caveat!)
PI explicitly greenlit publishing our Frontier-4 work with one clear rule:
**"instead of posting multiple PRs condense them, so instead of 5 PRs to the solved-conjectures repo just post a single one containing everything we are proposing/contributing."**

Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_FRONTIER4_OPEN_MATH_DEC12.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier4/README.md` FIRST!

## Deliverable 1 — ONE Single Condensed PR to `1337isnot1337/solved-conjectures`
1. Check `1337isnot1337/solved-conjectures` `main` + `PR #1668` (`feat/brown-mol-exact-threshold`, already open upstream — DO NOT duplicate or break `#1668`! Check whether `#1668` already covers our Brown–Mol `r >= 41` threshold; if so, note `#1668` cleanly in the PR body and condense ALL other verified Frontier-4 contributions into this ONE PR; if `#1668` is an earlier draft missing our exact threshold proof/checker, note cleanly without conflict!).
2. Create ONE clean condensed branch (on a fork of `1337isnot1337/solved-conjectures` under our active GitHub account — check `gh auth status` first!) against latest `upstream/main` bundling ALL verified Frontier-4 contributions cleanly organized into the repo's exact conventions (check `CONTRIBUTING.md` & directory structure first!):
   - `review/triangular-extrema` (`b64f4e4c1`): Triangular $D(n)$ sharp Pell gcd `1/2048` + inert odd $p>1$ ($p \mid \dots$, factors $\equiv 3,5 \pmod 8$) non-extension theorem + overview `(6,21)` / strict prefactor fixes.
   - `review/shifted-range` (`9ae99ad24`): Ma's `64` and `66` exact 7- and 2-piece phase profiles (minima `161/10618`, `3/202`) + 9 prior shifted examples refuting blanket `58–94` openness (with proper attribution!).
   - `review/six-speed-field-input` (`062b7b165`): Six-speed empty-stream false-positive bug fix rejecting `20` malformed cases + `233,125`-row replay verification.
   - Research notes / verified proofs & independent checkers where fitting repo structure: Conway-99 `1,224` two-cross-edge triangle-pair lower bound (improving `1,188`, `95` grids, `210,510` hexagons, `<=978` prisms, `2,097,152`-mask C++ check), distance-graph $k \ge 5$ local reduction, and Agnostic VC sharp $kt+1$ prefix!
3. Run the repo's own checks (`make`/tests/markdown/site validation if applicable) + `aletheia audit-check` on the new/changed files (`0` internal IDs `SOP-*`/`LPI-*`/`Frontier-4`/`W3O`, `0` host paths `[REDACTED_SECRET:unix_home_path]`, `0` model/vendor/CLI names, `0` secrets, `WEIGHTS=0`, `0` bare `assert`s!).
4. Open **EXACTLY ONE** clean, well-structured, `apros`-written PR to `1337isnot1337/solved-conjectures` (with clear section headings, honest scope/attribution, and exact verification commands!).

## Deliverable 2 — ONE Single Condensed PR to `Foundation-0/point-charges`
1. Inspect `studies/four-charge-shape-inertia` (`0a78a00e8`, `frontier4/coulomb/point-charges.patch`, `MUTUAL.md`, `MAXWELL.md`, `coulomb/lean.log`) and check latest `Foundation-0/point-charges` `main` + open PRs (`SOP-9`).
2. Push ONE clean branch and open **EXACTLY ONE** clean, `apros`-written PR to `Foundation-0/point-charges` containing BOTH:
   - Universal 4-free-charge equilibrium shape classification & spanning $N=d+2$ Hessian Morse index $m(N-m-1)$ (`MUTUAL.md`, `124` exact Hessians), AND
   - Sharp perturbative Maxwell-11 upper bound for 4 fixed positive charges (`MAXWELL.md`, `256` exact Hessians, attaining `3, 5, 7, 9, 11`, citing Kintali's lower bound), plus the verified Lean `4.36.0` quartic inequality (serialize any Lean build via `flock /tmp/astra_lean_pool.lock ...`!).
3. Run `aletheia audit-check` + `gh pr view` parity verification (`MERGEABLE`, `0` internal IDs/host paths/vendor names/secrets, `WEIGHTS=0`).

## Reporting
- Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_FRONTIER4_CONDENSED_RECEIPT.md` with exact PR URLs, commit SHAs, and check results.
- Post a `<=8`-line `[done]` message to the swarm board and call `swarm_wait` in the same final turn.
