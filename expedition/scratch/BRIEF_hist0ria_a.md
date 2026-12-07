# Mission: Excavate `hist0ria` Cluster A (Heritage & Lattice PRs)

You are a read-only Aletheia portal-excavation scout. Excavate these three interconnected GitHub portals thoroughly and concisely:

1. **`Foundation-0/hist0ria`** — repo metadata (`isPrivate`, description, defaultBranch, license), ALL branches & open PRs (SOP-9), and full excavation of **PR `#1`** (title, author, state, `headRefOid`, mergeable, CI check-runs, full file list, key code/Lean/math/historical-tradition contents, and outbound links per SOP-18).
2. **`Foundation-0/bayt-al-hikma` PR `#27`** — repo `isPrivate`, PR metadata (`headRefOid`, state, mergeable, CI check-runs), changed files & key diffs, Lean axiom/Choice/sorry hygiene if Lean is touched, AND exact file/content overlap or merge-conflict check against our open **PR `#26`**.
3. **`Foundation-0/incentre-lattices` PR `#114`** — repo `isPrivate`, PR metadata (`headRefOid`, state, mergeable, CI check-runs), changed files & key diffs, Lean axiom/Choice/sorry hygiene if Lean is touched, AND exact file/content overlap or merge-conflict check against our open **PR `#113`**.

## Hard Rules
- **STRICTLY READ-ONLY** on GitHub and local repo trees (no pushes, commits, comments, merges, or edits to repos).
- **Standalone `gh` commands** (never chain `gh` with `&&`, `;`, `||`, or `$(...)`).
- **Keep context thin (<150K):** use `rg -n`, bounded slices (`<=120L`), and helper scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` rather than multi-line `python3 -c` or raw huge diff dumps.
- **Zero secrets, zero host-path leaks in summaries, zero bare `assert`s in any helper scripts.**
- **Law 5 (`OWN_TERMS_FIRST`):** record each historical/cultural mathematical tradition's native terminology and objects faithfully BEFORE stripping labels to modern invariants.
- **Turn-0 Domain-Stripped Interposition (SOP-19):** strip all domain/cultural labels to raw mathematical/structural primitives and run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "hist0ria-cluster-A" --text "<domain-stripped primitives>" --json`
  Save the JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_INTERPOSE_A.json`.

## Deliverable
Write a crisp, evidence-backed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_CLUSTER_A.md` covering:
- Repo & PR ledger table (`repo`, `isPrivate`, `PR#`, `state`, `headRefOid`, `mergeable`, `CI`, `files`, `+/-`).
- Core mathematical/formal/historical objects in PR `#1`, `#27`, `#114` (own terms first -> exact operators -> numerical/algebraic invariants -> Lean theorem & axiom status).
- Exact conflict/synergy check vs `bayt-al-hikma#26` and `incentre-lattices#113`.
- Top `portal_ingest_interpose.py` hits across the 7 Aletheia pillars + concrete steelman/verification/cross-pollination opportunities & anomalies/gaps spotted.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, PR states/CI/conflicts, and top 3 findings) AND `swarm_wait` in the same turn.
