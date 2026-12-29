# N0 GitHub check — 2026-12-28 (UTC 21:20–21:40)

Tool: `gh search code`, `gh search issues --include-prs`, `gh api repos/.../issues/N`.
Raw per-repo log: `n0_code_search.log` (73 lines, 0 rate-limit errors after throttling).
First unthrottled pass hit the code-search limit (HTTP 403) after 3 queries; all queries were re-run at 7 s spacing.

## Global (all of GitHub)
| query | hits | verdict |
|---|---|---|
| code `"2612.15484"` | pragyaangaur/paperlane `data/days/2026-12-10.json` | arXiv daily listing, no math |
| code `"strong chromatic index" Ore`, `"Ore-degree" strong edge`, `StrongEdgeColouringOreDegree` | none | — |
| code `"2612.38967"` | paperlane listing; Matthew-Eucaristo `docs/questions.json` | listing / scrape table only |
| code `RainbowIndependent` | unrelated (domain lists, vjdad4m Erdős 579) | unrelated |
| issues `2612.15484` | FC #12716 (open issue), FC #12717 (open PR, statement only); lefttosolve2 #296423/#345266 (Δ² question, a different conjecture) | statement only, no proof |
| issues `strong chromatic index` | FC #12716/#12717/#6665; We-Solve #1422–1424 (Erdős #149 status); 1337isnot1337 #339 (Erdős–Nešetřil); others unrelated | none addresses Conj. 1.1 |
| issues `Ore-degree` | derekblair/math-proofs #307 (draft): bipartite **strong clique** bound β ≤ 0.2975 σ² — a clique bound, not χ'_s; lean4human packing repos (Kostochka–Yu packing) | not Conj. 1.1 |
| issues `2612.38967`, `rainbow independent` | FC #12710 (open issue), FC #12711 (open PR, statement only) | statement only |

## The six named repositories (code + issues, per query)
- **Caleshu/math-conjectures**: `15484`/`38967` hit only numeric IDs inside `computations/*.json`; `strong chromatic` hits `ResearchNotes/SwarmCheckpoints/2026-12-13/Erdos149/*` (Erdős #149, general graphs); `Ore degree` hits lollipop/hitting-time notes. No issue hits. **Not solved there.**
- **blakestone-x/math**: numeric collisions (`Square-Partitions`, `Greedy-Bh`, `Sun-affine16`); `strong chromatic` hits Lin–Lin semistrong edge colouring manuscript; `Ore-degree` hits random-completion notes. No issues. **Not solved there.**
- **Matthew-Eucaristo/math-problems**: `15484` → `problems/empirical-series/cases.json` (numeric); `38967`/`rainbow independent` → `docs/research-audit.md` line 597, a scrape table row listing arXiv 2612.38967 with its SHA-256, plus `docs/questions.json`, `docs/explore/q97.html`. No proof. No issues.
- **the-omega-institute/trureturing**: numeric collisions in Lean certificate files; issue #15484/#38967 are unrelated numbers; `strong chromatic` → Knor order-ten strong list-edge-colouring work (#45923/#45965), cubic graphs. **Not Conj. 1.1.**
- **1337isnot1337/solved-conjectures**: `strong chromatic`/`Ore-degree` → `results/erdos-nesetril/{AUDIT,PROOF}.md` (general graphs, 5Δ²/4 target) citing Peng–Wu's large **Ore-degree** Erdős–Nešetřil result (zenodo 25143307, bound 5θ²/16 for general graphs, which is weaker than θ²/4 for bipartite graphs); `results/strong-colorability` (Aharoni–Alon–Haxell). Issues #339, #1770. **Not Conj. 1.1.**
- **google-deepmind/formal-conjectures**: code search on default branch: no `15484`/`Ore-degree`/`38967` file (PRs unmerged); `strong chromatic` → Erdős 149/809/810, StrongEdgeColouring infra. Issues/PRs #12716, #12717, #12710, #12711 all **open**, statement-only (checked via `gh api`: `merged_at = null`).

## Verdict
No public claim of a proof, disproof, or θ = 7 case of arXiv:2612.15484 Conjecture 1.1 was found.
The conjecture is N0-open on GitHub as of 2026-12-28. Target 1 is admissible.
