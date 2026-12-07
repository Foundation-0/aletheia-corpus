# PR #7: Map of the team's own symbols and of work that starts from raw data

- **URL:** https://github.com/Foundation-0/cave-expedition/pull/7
- **Author:** orda-aska
- **State:** open (merged_at=None, draft=True)
- **Created:** 2026-11-22T04:29:19Z | **Updated:** 2026-11-22T04:35:30Z
- **Base:** `main` (`a126bfdf9ee58285039299e5dccade3918f7efa5`) <- **Head:** `outside/symbology-and-raw-data-map` (`a6b919ad21c2701a5b4eb00033652e380f7804b2`)
- **Merge Commit SHA:** `8578530ea01b3daea592ed9f384ba0b8e8830df0` | **Commits:** 2 | **Changed Files:** 4

## Body

Adds a read-only map to `verification/outside/symbology-and-raw-data-map/`. Built on 2026-11-21 from open PRs and default branches. Nothing was run. A second pass over the rest of the organization (51 repos, 45 opened) is in section 8 of the README. Closed PRs, issue comments and the 6 non-public repos are not covered.

Findings, each with repo, path, line and commit:

- The eight Aletheia glyphs are each defined through a standard construct. Seven add nothing beyond it. One, ⫩, has a graded output and comes from software testing.
- "0 in 227,540" counts Lean files scanned for name clashes. No scan script was found.
- No study read, in 45 of 51 repos, starts from measured data without a prior model. No raw instrument file is committed. Three repos fetch data at run time without input hashes.
- `continuum.md` line 16 states a result. No run on measured telemetry was found behind it. What exists runs on simulated systems.
- A reading of the Gate 5 check in PR #5: the borrowed label failed, and a bridge between two kinds of elimination survived.

Files: `README.md`, `GLYPHS.md`, `EVIDENCE.md`, `SEARCHES.md`.

Follows from PR #6, the pre-registered raw-data test. A method proposal is filed separately as Foundation-0/aletheia PR #9.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


