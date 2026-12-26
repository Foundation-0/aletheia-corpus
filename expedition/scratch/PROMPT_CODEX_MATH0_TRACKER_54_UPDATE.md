# Task: Holistic Breakthrough Showcase Refresh on `Foundation-0/math0#54` (Breakthrough Tracker)

You are updating **`Foundation-0/math0` Issue `#54`** (`https://github.com/Foundation-0/math0/issues/54`, the canonical Breakthrough Tracker for `Foundation-0/math0`) so that a downstream GitHub Pages site-building agent has a **complete, authoritative, holistic reference** to build a public Breakthrough Showcase on the `Foundation-0/math0` repo page.

## Mandatory Prerequisites & Constraints
1. **MANDATORY `apros` Voice (`SOP-24`):** BEFORE writing ANY prose for GitHub, read BOTH:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
   Write in Raz's authentic voice: direct, dense conceptual movement, honest scope/uncertainty tags, British spelling where natural (`generalised`, `factorised`, `minimise`, `normalised`), zero hype, zero stock intros ("In this comprehensive overview...", "We are excited to announce..."), zero generic AI filler.
2. **Strict Public Hygiene (`SOP-11b` / `SOP-13` / `SOP-24`):**
   - ZERO internal tracking IDs anywhere in GitHub text (NO `LPI-*`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `FS-0*`, `PQ-*`, `M2ML-*`, `#78xx`, `Cycle 99`, `Wave 4`, `N0`/`N1`/`N2` internal shorthand — write plain standard mathematical provenance like "original theorem", "tightened bound", "exact-rational verifier", "Lean 4 zero-sorry").
   - ZERO local host paths (`[REDACTED_SECRET:unix_home_path]`, `~/Projects/...`, `/tmp/...`), ZERO secrets, ZERO AI vendor/model/CLI names (`Gemini`, `Claude`, `Codex`, `Astra`, `Opus`, `OpenCode`, `Devin`, `SubQ`, etc.), ZERO `Co-Authored-By`.
   - **ZERO `lake build` or `leanchecker` runs** (`LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`). Read-only git/GitHub inspection only!
   - Clone/inspect ONLY under `$HOME/.cache/aletheia-work/math0-tracker-54` using HTTPS (`https://github.com/Foundation-0/math0.git`), and `rm -rf` that directory before exiting (`CLEANUP_OK=YES`).

## Exact Execution Steps
1. **Full Live Excavation of `Foundation-0/math0` (NO Guessing, NO Memory-Only Citations):**
   - Read the existing issue `#54` body and comments:
     `gh issue view 54 --repo Foundation-0/math0 --json title,body,comments`
   - Enumerate ALL merged PRs and ALL currently open PRs on `Foundation-0/math0`:
     `gh pr list --repo Foundation-0/math0 --state all --limit 200 --json number,title,state,mergedAt,headRefName,url`
   - Shallow-clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0-tracker-54`, inspect `README.md`, `git log -n 80 --oneline`, top-level directories, Lean files/modules, Python exact verifiers, and open PR diffs/summaries (via `gh pr view <num> --repo Foundation-0/math0 --json title,body,files,headRefOid,state` for recent merged and ALL open PRs — especially PRs `#105` through latest including `#133`, `#135`, `#143`, `#147`, `#150..#165+` and any brand-new open PRs such as quantized caustic geometry / parity SNF `#158` / Zarankiewicz duals `#159` / Tao ISP / Moran-Cordella Riesz simplex / Cerny connected-swap / Trifference `T_8` / `Q_{21}` forcing / Fermat quotient lifts / binomial supercongruences `mod p^{3r}` / Faulhaber `K=p-1` wall / Morita `Gamma_p` / `all-r` Fuss-Catalan quasimodular Weierstrass / Catalan-Strassen / Delsarte / etc.).
   - Also check existing `Foundation-0/math0` GitHub Pages / `docs/` / `index.html` if any exists on `main` or `gh-pages` branch so the tracker aligns cleanly with existing site structure.
2. **Design a Holistic, Site-Builder-Ready Reference on Issue `#54`:**
   - **Update the Issue `#54` body** (`gh issue edit 54 --repo Foundation-0/math0 --body-file ...`) so the top of `#54` serves as the single authoritative **Master Breakthrough Showcase Reference** (preserving all prior historical milestones/links that were already on `#54`, never silently deleting verified older breakthroughs!).
   - Structure the refreshed `#54` body so a site-building agent can turn it directly into a rich, accurate showcase page without hunting across 160 PRs:
     1. **Overview & Verification Discipline** (concise `apros` intro: what `Foundation-0/math0` is, exact verification standards — Lean 4 zero-`sorry` / axiom-clean vs exact-$\mathbb{Q}/\mathbb{Z}$ Python certificates vs merged vs open-PR status, exact counts verified live from the repo).
     2. **Flagship Showcase Highlights (Top 8–12 Headline Breakthroughs)** — for each flagship entry:
        - Plain-language headline & why it matters (for a general scientific/mathematical reader on the web page).
        - Exact mathematical statement / key closed-form formula / sharp threshold or counterexample.
        - Concrete verification status (merged `main` commit or open PR `#NNN`, exact files/paths inside `Foundation-0/math0`, Lean 4 module & theorem/axiom count if formalized, exact-$\mathbb{Q}/\mathbb{Z}$ verifier coverage, Palomar / AlphaXiv / peer cross-links where public & verified in repo).
        - Suggested visual/interactive card cue for the site builder (e.g., Newton-polygon bend diagram, $r$-family Fuss–Catalan table, phase-boundary caustic plot, etc.).
     3. **Complete Thematic Breakthrough Catalogue** covering ALL verified `Foundation-0/math0` breakthroughs grouped cleanly by mathematical domain:
        - Modular Forms, Quasimodular Series & Generating Functions (`all-r` Fuss–Catalan / Burgers / Weierstrass, Hanna A355360/A355350 cross-pollination, etc.)
        - $p$-adic Analysis, Supercongruences & Tropical/Newton-Polygon Obstructions (binomial supercongruences `mod p^{3r}`, Faulhaber $K=p-1$ wall, Morita $\Gamma_p$ / Wolstenholme prime $p=3109$, Fermat quotient lifts, etc.)
        - Analytic Number Theory, Prime Patterns & Arithmetic Forcing (Tao ISP beyond-companion shielding, affine prime triples, etc.)
        - Extremal Combinatorics, Coding Theory, Automata & Discrete Geometry (Trifference pair-LP wall & $T_8$, Černý connected-swap bounds, Zarankiewicz duals, $Q_{21}$ forcing, Moran–Cordella Riesz simplex, etc.)
        - Algebra, Lattices, Matrices & Exact Caustic/Spectral Geometry (parity Smith normal form, reduced quotient obstructions, quantized caustic geometry / orthogonal $\ell_1/\ell_2$ conservation / Puiseux bit-loss if open, Strassen converse, etc.)
        - Foundational & Earlier `math0` Milestones (preserved cleanly from prior `#54` entries & `main` history).
     4. **Currently Open PRs Ready to Include in Showcase** — explicit table of open PRs (`#NNN`, branch, HEAD SHA, status, concise claim) so the site builder can include or badge them accurately without waiting for merges.
     5. **Site-Builder Integration Notes** — recommended section hierarchy, live repo paths (`README.md`, per-theorem folders), verification badge taxonomy (`Merged · Lean 4`, `Merged · Exact-Q`, `Open PR · Verified`), and strict provenance rules (link directly to exact `math0` PRs/files/commits; distinguish proved theorems from finite-range exact certificates).
   - **Post a short changelog comment** on `Foundation-0/math0#54` (`gh issue comment 54 --repo Foundation-0/math0 --body-file ...`) summarizing what was added/updated in this showcase refresh.
3. **Self-Audit & Cleanup:**
   - Run a local Python check (`python3 -I -B`) verifying the final markdown body + comment have: `0` forbidden internal IDs (`LPI-`, `SOP-`, `EXP-`, `Track S`, `CS-`, `KG-`, `AUDIT-`, `FS-0`, `M2ML-`, `PQ-`), `0` host paths (`/home/`), `0` AI vendor/model names, `0` secrets, and every referenced PR number actually exists in the live `gh pr list` JSON.
   - Delete `$HOME/.cache/aletheia-work/math0-tracker-54`.
   - Write a compact `<=25`-line receipt to `$HOME/Projects/expedition/scratch/math0_tracker_54_update_receipt.txt` with:
     `ISSUE_URL=https://github.com/Foundation-0/math0/issues/54`
     `COMMENT_URL=...`
     `BODY_BYTES=...`
     `TOTAL_PRS_AUDITED=...`
     `MERGED_BREAKTHROUGHS_INDEXED=...`
     `OPEN_PRS_INDEXED=...`
     `FLAGSHIP_COUNT=...`
     `APROS_CHECK=PASS`
     `HYGIENE_SCAN=PASS (0 internal IDs, 0 host paths, 0 vendor names, 0 secrets)`
     `LAKE_BUILDS=0`
     `GPU_RUNS=0`
     `SPEND_USD=0`
     `THIRD_PARTY_PRS=0`
     `CLEANUP_OK=YES`
