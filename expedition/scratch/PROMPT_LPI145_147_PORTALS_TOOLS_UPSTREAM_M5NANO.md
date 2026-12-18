You are executing Wave 1 fast reconnaissance for LPI-145, LPI-146, and LPI-147 (strict SOP-9, SOP-10, SOP-18, SOP-19, SOP-23; read-only vs remote repos; do NOT modify any git repo or submit any PR).

Create working dir `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/` and inspect ALL 4 targets thoroughly:

1. **LPI-145 — `https://research.google/blog/mathematical-proof-discovery-with-gemini`**:
   - Fetch the full webpage HTML/text (via `curl -fsSL` or Python `urllib`), extract EVERY key claim, theorem, proof architecture, benchmark/result, and EVERY outbound link (arXiv papers, GitHub repos, Lean proofs, datasets — SOP-18!).
   - Run Turn-0 domain-stripped interposition:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Google Research: Mathematical proof discovery with Gemini" --text "<stripped key primitives>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/sop19_gemini_proof.json`
   - Note any direct convergence with `lsernau/abc-lean`, `Foundation-0/math0`, Erdős problems, or Aletheia's proof workflow.

2. **LPI-146A — `https://github.com/Cranot/roam-code`**:
   - Use `gh api` (read-only) to inspect repo metadata, license, README, file tree, non-main branches, open PRs, recent commits/releases, and author `Cranot`'s public repos (`isPrivate==false`, SOP-9/10).
   - Assess exact capabilities (CLI? MCP? Python/Rust/Go? Graph/AST/symbol-map? Does it support Lean/Python/TS?) and how it could concretely weave into Aletheia (e.g., SOP-20 context-budget symbol navigation, `aletheia-research` codebase/Lean graph queries, replacing slow `rg` sweeps). Note install footprint & security/license check.

3. **LPI-146B — `https://github.com/1337isnot1337/cops`**:
   - Use `gh api` (read-only) to inspect `1337isnot1337/cops` metadata, license, README, full file tree, non-main branches, open PRs, issues, recent commits, AND check `1337isnot1337`'s other recent public repos (`SOP-10`, check what's new since our last sweep!).
   - Read the key source files of `1337isnot1337/cops` (via `gh api` raw content or shallow read-only clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_repo/`) so we understand EXACTLY what `cops` does!
   - Identify:
     (a) How `cops` weaves into Aletheia (our verification / Lean / proof-search / Kaizen / multi-CLI pipeline), AND
     (b) Concrete bugs, missing features, Lean/Aletheia-derived improvements, or cross-pollinations we could contribute back to `1337isnot1337/cops`!

4. **LPI-147 — Upstream Contribution Audit (`google-deepmind/formal-conjectures` & `facebookresearch/atlas-lean`)**:
   - Fetch `CONTRIBUTING.md`, `README.md` (submission guidelines), `lean-toolchain`, and `lakefile` for BOTH `google-deepmind/formal-conjectures` and `facebookresearch/atlas-lean` via `gh api`.
   - Scan our own local verified work in `[REDACTED_SECRET:unix_home_path]/Projects/math0/` (and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` or recent math0 PRs via `gh pr list --repo Foundation-0/math0 --state all --limit 25`) to list the **Top 6 concrete, already-verified (or nearly ready) upstream PR candidates** we have that build on or solve/extend work in `formal-conjectures` and `atlas-lean` (e.g., solved/disproved Erdős problems, Bell numbers, Hadamard Gaussian tail / `atlas-lean#41883`, Weierstrass $p^2$ / Fuss-Catalan, Černý, ISP, Delsarte, Strassen, Riesz simplex, plus the upcoming `abc-lean` Erdős corollaries!). Check for zero PR collisions!

Deliverables:
- Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/FULL_RECON_LPI145_147.md`
- Compact executive summary (`<=38` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/SUMMARY_LPI145_147.md` covering all 4 targets with exact facts, outbound links, Aletheia weaving plan, and top ranked upstream PR candidates (for `1337isnot1337/cops`, `google-deepmind/formal-conjectures`, `facebookresearch/atlas-lean`).
