# Fresh Portal Scout: `1337isnot1337/solved-conjectures` & `google-deepmind/formal-conjectures` (Dec 26 Wave)

## Goal
Check BOTH repositories for fresh activity (new commits, branches, open PRs, issues, newly solved/open conjectures since Dec 24, 2026) and identify the top 3 concrete, high-impact, falsifiable open mathematical targets where exact combinatorics/LP/spectral/Lean methods can score a genuine `N2` breakthrough (and check for any cross-pollination with our `Foundation-0/math0`, `incentre-lattices`, `point-charges`, `definition`, or `SphereMap` work).

## Mandatory Enumeration (SOP-9 + SOP-10)
Use `gh api` (read-only) to inspect:
1. **`1337isnot1337/solved-conjectures`**:
   - Recent commits on default branch (last 20)
   - Non-default branches and open/recently merged PRs
   - New solved conjectures added since Dec 20, 2026: what exact operators/proof techniques did they use, and do ANY of their lemmas/techniques unlock open problems in our repos or leave natural open extensions/sharpenings?
   - Also check `1337isnot1337`'s other public repos (`isPrivate==false`, recent pushes).
2. **`google-deepmind/formal-conjectures`**:
   - Recent commits & open PRs (last 25) to avoid duplicate work (Law 4!).
   - Specifically check open problems in:
     - Discrete geometry / sphere packing / `CohnElkies` (Green Open Problem 42) / spherical-cap discrepancy (`ErdosSphericalCapDiscrepancy`)
     - Graph theory / domination / independent sets / Taletskii / Turan / Ramsey / extremal combinatorics
     - Number theory / Erdős problems / algebraic/analytic inequalities where an exact witness, transfer-matrix family, or rational LP dual certificate can refute or prove the statement!
   - Also check if any `google-deepmind/formal-conjectures` PR or issue already touches `Taletskii` or `Erdos 934`!
3. Check our existing `Foundation-0/math0` open PRs (`gh pr list --repo Foundation-0/math0 --state open --limit 30`) so we NEVER duplicate an already-solved or in-flight problem.

## Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scout_conjectures_dec26/FINDINGS.md` (`<=40` lines) containing:
- Latest commits/PRs in `1337isnot1337/solved-conjectures` (with exact SHAs/dates & concrete cross-pollination operators)
- Latest commits/PRs in `google-deepmind/formal-conjectures` (with duplicate-avoidance checks on `Taletskii`, `Erdos 934`, `CohnElkies`, `SphericalCapDiscrepancy`, `Bukh`)
- Ranked Top 3 crisp, un-claimed, high-value `N2` attack targets (exact problem statement, file/URL in `formal-conjectures`, why exact arithmetic / transfer matrix / LP dual / Lean can break it, and a strict Stage-1 kill gate!).
