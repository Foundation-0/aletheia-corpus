# Mission: Excavate `hist0ria` Cluster B (Math, Aletheia & Cave-Expedition PRs)

You are a read-only Aletheia portal-excavation scout. Locate the exact GitHub `owner/repo` (check `Foundation-0/*`, `ahrazzle/*`, `Moissanite-Labs/*`) and excavate these three interconnected portals thoroughly and concisely:

1. **`math0` PR `#77`** — verify `owner/repo`, `isPrivate`, branches/open PRs (SOP-9), full PR `#77` metadata (title, author, state, `headRefOid`, mergeable, CI check-runs), changed files & key diffs (theorems, Lean/Python/math objects, axiom/Choice/sorry hygiene, tests).
2. **`aletheia` PR `#145`** — verify `owner/repo`, `isPrivate`, branches/open PRs (SOP-9), full PR `#145` metadata (`headRefOid`, state, mergeable, CI check-runs), changed files & key diffs (new gates, skills, rules, SOPs, methodology upgrades, or historical-expedition tooling).
3. **`cave-expedition` PR `#38`** — verify `owner/repo`, `isPrivate`, branches/open PRs (SOP-9), full PR `#38` metadata (`headRefOid`, state, mergeable, CI check-runs), changed files & key diffs (cave discoveries, cross-cultural links back to `hist0ria`, outbound links per SOP-18).
4. **Author-Graph & Cross-PR Dependency Check (SOP-10):** briefly note whether the PR author(s) opened any other sibling `hist0ria` public repos/PRs or cross-references linking all 6 PRs (`hist0ria#1`, `math0#77`, `aletheia#145`, `incentre-lattices#114`, `bayt-al-hikma#27`, `cave-expedition#38`).

## Hard Rules
- **STRICTLY READ-ONLY** on GitHub and local repo trees (no pushes, commits, comments, merges, or edits to repos).
- **Standalone `gh` commands** (never chain `gh` with `&&`, `;`, `||`, or `$(...)`).
- **Keep context thin (<150K):** use `rg -n`, bounded slices (`<=120L`), and helper scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` rather than multi-line `python3 -c` or raw huge diff dumps.
- **Zero secrets, zero host-path leaks in summaries, zero bare `assert`s in any helper scripts.**
- **Law 5 (`OWN_TERMS_FIRST`):** record native concepts faithfully BEFORE stripping labels to raw mathematical/structural primitives.
- **Turn-0 Domain-Stripped Interposition (SOP-19):** strip domain/cultural labels to raw primitives and run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "hist0ria-cluster-B" --text "<domain-stripped primitives>" --json`
  Save the JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_INTERPOSE_B.json`.

## Deliverable
Write a crisp, evidence-backed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_CLUSTER_B.md` covering:
- Repo & PR ledger table (`owner/repo`, `isPrivate`, `PR#`, `state`, `headRefOid`, `mergeable`, `CI`, `files`, `+/-`).
- Core mathematical/methodological/formal/cave objects in `math0#77`, `aletheia#145`, `cave-expedition#38` (own terms first -> exact operators -> invariants -> Lean/Python verification status).
- Cross-PR architecture / dependency graph linking `hist0ria#1` to the other 5 PRs, plus any sibling public repos/PRs found.
- Top `portal_ingest_interpose.py` hits across the 7 Aletheia pillars + concrete anomalies, review opportunities, or forward unlocks spotted.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, exact `owner/repo` + PR states/CI, and top 3 findings) AND `swarm_wait` in the same turn.
