# Portal Excavation & N0 Audit — `https://github.com/KromeMint/Published-For-Public-Review` (SOP-9 / 10 / 18 / 19)

**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/` (create if needed).

## Mission (Zero-Skim, Exact-Operator Excavation)
Excavate `https://github.com/KromeMint/Published-For-Public-Review` completely and honestly (default **N0** until verified):

1. **Full-Repo, Full-Branch & Open-PR Excavation (`SOP-9`):**
   - Clone `https://github.com/KromeMint/Published-For-Public-Review` into `/tmp/portal_kromemint` (inspect size first via GitHub API / `gh api` or `git ls-remote`; if huge, sparse/shallow cleanly).
   - Enumerate ALL branches (not just `main`), tags, commits, open/closed PRs, and issues (`gh api` or `curl -sL https://api.github.com/repos/KromeMint/Published-For-Public-Review/...`).
   - Inventory EVERY document, PDF, `.tex`, `.lean`, `.py`, `.md`, script, and proof artifact in the repo. Read full texts (no skimming!).
2. **Author-Graph Expansion (`SOP-10`) & Nested-Link DAG (`SOP-18`):**
   - Scan `KromeMint`'s public GitHub repos (`https://api.github.com/users/KromeMint/repos?per_page=100`, `private == false` only) for sibling proofs, toolchains, Lean repos, or prior versions.
   - Follow depth-1/depth-2 public outbound links (arXiv, Zenodo, OSF, blogs, sibling repos; NO CAPTCHA bypass).
3. **Rigorous Mathematical & Verification Audit (`Laws 2, 3, 4`):**
   - For each claimed result/paper/proof in the repo: extract exact theorem statements, proof structure, key inequalities/operators, and any formal/computational verification present (`sorry`/`admit`/axioms if Lean; reproducible tests if Python).
   - Steelman first (Law 2), then inspect for hidden gaps, non-standard assumptions, or genuine breakthroughs! Tag every claim honestly (`N0` / `N1` / `N2`, `VERIFIED` / `UNVERIFIED_CANDIDATE` / `GAP_IDENTIFIED`).
4. **Turn-0 Domain-Stripped Bare-Operator Interposition (`SOP-19`):**
   - Strip domain vocabulary (`Stage A -> B`) into raw mathematical operators (covering/packing, spectral gaps, modular lattices, renormalization, CAT(0)/filtrations, Farkas/LP, CRT, invariants, etc.).
   - Run:
     ```bash
     python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
       --title "KromeMint/Published-For-Public-Review" \
       --text "<bare-operator text>" --json \
       > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/interpose_kromemint.json
     ```
   - Map exact-operator convergences & rejections across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`/`point-charges`/`fractals`/`definition`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) with falsifiable Stage-1 kill gates for every promoted hit!
5. **Deliverables (Dual-Layer Style — `LPI-306`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/PORTAL_KROMEMINT.md` (jargon-free first-principles human summary at top, then full deep technical inventory, proof/code audit, author graph, interposition table, and kill-gated convergence strikes).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/SUMMARY_KROMEMINT.md` (`<= 25` lines).
   - Delete `/tmp/portal_kromemint` before exiting (keep any small downloaded key PDFs if <15 MB in `scratch/portal_sweep_dec23_b/`).
