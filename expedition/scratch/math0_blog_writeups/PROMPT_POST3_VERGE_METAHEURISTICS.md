You are drafting Blog Post 3 for the public `Foundation-0/math0` blog (staged for Raz's teammate to drop straight into the site rework; do NOT edit `Foundation-0/math0/`).

### Mandatory Writing Style (`apros`)
FIRST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/` if a style gate script exists).
Follow `apros` strictly:
- Raz's voice: direct, dense conceptual connections, clear causal chain, honest about uncertainty/falsifications/scope, British spelling (`optimisation`, `generalise`, `colour`, `behaviour`, `normalise`, `centre`, `programme`, `minimise`, `maximise`, `analyse`).
- **STRICT PUNCTUATION:** ZERO em dashes (`—`, U+2014) and ZERO en dashes (`–`, U+2013) anywhere in the file (not in frontmatter, not in prose, not in tables). Use commas, colons, parentheses, or ASCII hyphens `-` where appropriate.
- **STRICT HYGIENE:** ZERO local filesystem paths (no `[REDACTED_SECRET:unix_home_path]`, no usernames, no scratch paths), ZERO internal project/task/tracking IDs (no `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `KG-*`, `SGQ4`, `G1-R2`, `B3`, `#45xx`), ZERO private repo names. Reference only public repos, public PRs/commits, published literature, and mathematical objects.

### Primary Sources to Read & Verify (DO NOT invent numbers; re-verify key claims directly!)
1. Public repo & PR: `[REDACTED_SECRET:unix_home_path]/Projects/verge` (branch `feat/regime-gated-meta-search`, commit `21971f5032815b8e3c62d5e86549f393f66d34e9`, live PR `https://github.com/Foundation-0/verge/pull/34`).
   Read key public files:
   - `[REDACTED_SECRET:unix_home_path]/Projects/verge/verge/meta_search.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/verge/lean/VergeCore/MetaSearch.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/verge/benchmarks/` (find the regime-gated meta-search benchmark script and JSON evidence in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/verge_final_evidence/` or `[REDACTED_SECRET:unix_home_path]/Projects/verge/`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/verge/README.md` or docs added in PR #34.
2. Receipts & ablation reports (use for exact verified numbers & ablation story; strip all internal IDs from your public post!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/RECEIPT_VERGE_FINAL_BUILD.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_aco_verge_obstructions/THEORY_VERGE_ACO_ASTRA.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_aco_verge_obstructions/REPORT_LPI284B_BENCHMARK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/THEORY_AND_REPORT_LPI285_BEES_VERGE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/FINDINGS.md`

### Post Brief — Blog Post 3
- **Output path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/03-stripping-aco-and-bees-for-exact-proof-search.md`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_POST3.md` (<=12 lines: filename, word count, SHA-256, hygiene counts, `apros` gate result, commands re-run, and any caveats/departures from the brief).
- **Frontmatter (YAML):** `title`, `slug: stripping-aco-and-bees-for-exact-proof-search`, `date: 2026-12-22`, `category: systems-and-methodology`, `tags`, `summary`, `status: draft`.
- **Target length:** ~1,800 to 2,400 words.
- **Core thesis & narrative arc:**
  1. **The question:** What actually survives when you try to graft classic bio-inspired metaheuristics (Ant Colony Optimisation and the Bees Algorithm) onto an exact rational/Lean proof-search engine (`Foundation-0/verge`)? Most papers add bells and whistles and celebrate an aggregate score; we ran matched ablations, exact-rational theory, and Holm-corrected 20-seed benchmarks to see what actually works and what actively hurts.
  2. **The surprise (and the cuts):** Almost all of the real speedup comes from exact algebraic structure, not biological metaphor. Graded positive pheromone trails actively *hurt* exact search when unverified decoys earn positive credit, amplifying traps instead of escaping them. Local ACS evaporation, Physarum dynamics, and centre-only anti-pheromone were killed by ablation rather than kept as decoration.
  3. **Four concrete failures that forced the unified design (the exact mechanisms):**
     - **Repulsion-inversion on mixed orbits:** Why naive leverage repulsion inverted on Suite S2 when port degree exceeded width ($k_p > w$), and how the opt-in gated repulsion fixed it (`80/80` layers at median `1` vs `72.5` without).
     - **Tabu loop collapse on orbit quotients:** Why naive orbit tabu collapsed (`2/80` on Suite S4a), and how two-stage orbit-first with unvisited/raw fallback lifted it to `80/80` (`median 458.5` vs `48/80` `median 647.5`, exact two-sided sign test `p = 41/262144`, Holm `287/131072`).
     - **Verified-only credit (`A_safe`) vs decoy amplification:** Why unverified partial scores poisoned the Bees+ACO braid on decoy-heavy suites (Suite B dropping to `13/40` or `4/20` under naive trails), and how verified-only retention plus certified circuit decomposition and equal-ratio grouping brought Suite B to `20/20` (`median 382` vs canonical `8/20`) and broke the `G(16,8)` block-trap (`20/20`, `median 527.5` vs hybrid `11/20`), matching our exact closed-form separation theory (`m(m^2+2)` vs `< 3.5m` for coupled exact search, and exponential `>= 5.9e13` vs `4,020` on `G(32,s)`).
     - **Terminal firewall (`Gate 4`) & formal invariants:** Why heuristic search is never allowed to certify anything: isolated exact replay, per-goal sound-gate firewall, and `7/7` Pure-`Init` Lean 4.36.0 mandatory guarantees (`128/128` theorems with empty axiom lists `[]`, `lake build` and `leanchecker --fresh` both `RC=0`, `0` sorry, `1,671` checks, `355/355` tampers rejected, `0/23` Holm-corrected regressions, `0/3` null signals).
  4. **Honest scope & limitations:** Explicitly note where the unified engine still stalls (e.g. Suite D `0/20`, Suite A `13/20`, Suite C `18/20`), that the synthetic benchmark suites test specific failure modes rather than arbitrary theorem proving, and link directly to `Foundation-0/verge` PR #34 (`commit 21971f5032815b8e3c62d5e86549f393f66d34e9`) so readers can inspect and reproduce every check.

### Verification before finishing
1. Run at least one live sanity check on `[REDACTED_SECRET:unix_home_path]/Projects/verge` (e.g. `python3 -I -B` verification of tests or the receipt numbers against the repo files) without creating `__pycache__`.
2. Run the `apros` prose/style checker (if present under `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/`) and a zero-leak hygiene check (`0` em/en dashes, `0` `/home/` paths, `0` internal IDs, valid YAML frontmatter) on your output file.
3. Write `RECEIPT_POST3.md` (<=12 lines).
