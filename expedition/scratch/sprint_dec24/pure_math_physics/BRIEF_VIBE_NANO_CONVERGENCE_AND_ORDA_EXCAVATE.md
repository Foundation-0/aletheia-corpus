# Read-Only Excavation Brief: Unanswered Peer PRs (`orda-aska`) + `solved-conjectures` / `formal-conjectures` Convergence Scout

## 0. Scope & Mandate
Read-only GitHub excavation via `gh` CLI (CPU-only, NO git pushes, NO GitHub comments/PRs, NO GPU/Lean builds). Keep all shell outputs bounded (`head`/`tail`/`jq`).

## 1. Part A — Excavate Unanswered `orda-aska` Apple-Silicon Peer PRs (4 Items)
Inspect exact PR metadata, files changed, commit summaries, claims, scripts, and latest comments for:
1. `Moissanite-Labs/holosphere` PR `#35` (H1 SU(2)/Spin(4)/2I gate stability study — zero comments)
2. `Moissanite-Labs/holosphere` PR `#32` (follow-up pointer to paired H13 CDQI v4 16c ANE study)
3. `Moissanite-Labs/weft-loom` PR `#63` (sparse-query zonotope rank cliff study — zero comments)
4. `Moissanite-Labs/weft-loom` PR `#59` (M1 Max cross-arch replay follow-up on `4e62955`)

For each PR, extract:
- Exact head SHA, changed files, headline quantitative claims / mathematical operators, and any open questions or requests left for us,
- Concrete, falsifiable cross-checks or convergences with our recent `kernels#98-#102`, `physics0#40-#42`, `quotient-lp-bounds#52`, and `continuum#106` work so a follow-up peer reply can add genuine verification value (not generic praise).

## 2. Part B — Excavate Recent Pure-Math Convergence Targets (`solved-conjectures` & `formal-conjectures`)
Inspect recent activity (Dec 25–30, 2026) on:
1. `1337isnot1337/solved-conjectures`:
   - Merged PRs `#3929` and `#3930` (FarzanAhmedHossain Lean graph-expansion work)
   - Issue `#3904` (Hagihara Example 3.7 exact-witness proposal)
   - Issue `#3931` (nightly Lean verification of `main` failing — exact failing file/error!)
   - Issues `#3644`–`#3658` (pick top 5 most tractable / highest-value conjecture proposals amenable to exact-rational SDP/SOS, Flag Algebras, QEC, or finite exact witness search)
   - Open PRs `#3792` and `#1235/#1236/#1237` (brief check for overlap with our exact bounds)
2. `google-deepmind/formal-conjectures`:
   - Check `gh pr list` (last 10) and `gh api repos/google-deepmind/formal-conjectures/commits?per_page=10` for any newly added combinatorics, graph theory, discrete geometry, number theory, or coding-theory conjectures matching our exact-rational SDP/SOS/Flag-Algebra or exact-witness toolkits.

## 3. Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PEER_AND_CONJECTURE_EXCAVATION_DEC30.md` structured cleanly into:
- **Section 1:** Exact action table for the 4 unanswered `orda-aska` PRs (`holosphere#35/#32`, `weft-loom#63/#59`) with concrete verification/ping-pong next steps,
- **Section 2:** Exact technical summary of `solved-conjectures` (`#3929/#3930`, `#3904`, `#3931`, top `#3644–#3658` candidates) & `formal-conjectures` recent updates,
- **Section 3:** Top 3 highest-EV pure-math / convergence strike candidates ranked by tractability, exact-operator fit, and honest `N1/N2` upside.
