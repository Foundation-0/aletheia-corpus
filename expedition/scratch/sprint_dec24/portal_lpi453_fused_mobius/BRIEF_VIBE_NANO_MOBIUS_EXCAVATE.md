# VIBE-NANO-MOBIUS-EXCAVATE · Full Portal Excavation & Turn-0 Bare-Operator Interposition for lianglongwu01/fused-mobius-transformer

## Strict Rules
- **H4 NON-CLAUDE DOMAIN:** ML / transformer / GPU kernel portal. Do NOT invoke Claude or any Claude CLI.
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/`.
- Zero fabricated numbers, zero skimming: read the actual repo files, kernels, math derivations, benchmarks, branches, PRs, issues, and author repos directly.

## Required Excavation Steps (SOP-9, SOP-10, SOP-18, SOP-19, LPI-346)
1. **Clone & Inspect Full Repo (`https://github.com/lianglongwu01/fused-mobius-transformer`):**
   - Clone into `/dev/shm/mobius_portal_repo` (clean up `/dev/shm/mobius_portal_repo` or keep only clean T0 harvest JSON/MD in `$D453` — do NOT pollute `$EXP` with `.git` or `__pycache__`).
   - Read ALL README/docs, core mathematical definitions, Triton/CUDA/PyTorch fused Möbius kernels, benchmarks, tests, and config files. Record exact file tree, commit SHA, license, and key equations verbatim!
2. **SOP-9 Full-Branch & Open-PR Excavation:**
   - Use `gh api repos/lianglongwu01/fused-mobius-transformer/branches`, `/pulls?state=all`, `/issues?state=all`, `/releases` to enumerate EVERY branch (including non-`main` vs `main` diffs), PR, issue, and release.
3. **SOP-10 Author-Graph Expansion (`lianglongwu01`):**
   - Use `gh api users/lianglongwu01/repos --paginate` to enumerate ALL public repos (`isPrivate==false`) of `lianglongwu01` (names, descriptions, languages, stars, updated_at, non-default branches/PRs if relevant to Möbius/hyperbolic/transformers/kernels/geometry) and check their GitHub bio / website / linked papers / HF profile if public.
4. **SOP-18 Nested-Link DAG:**
   - Extract ALL outbound links (arXiv papers, blog posts, Hugging Face repos, sibling GitHub repos, datasets) from README, docs, and code comments; fetch public metadata/abstracts (no CAPTCHA bypass) and save `NESTED_LINKS_DAG.json`.
5. **SOP-19 Turn-0 Domain-Stripped Interposition (7 Pillars):**
   - Strip all ML/brand labels (Stage A -> Stage B) down to bare exact mathematical/systems operators (e.g., Möbius gyrovector addition $x \oplus_c y$, Poincaré ball / Lorentz hyperboloid / $\mathrm{PSL}(2,\mathbb{C})$ conformal action, tangent-space log/exp maps, Cayley/stereographic lift, fused SRAM tiled matmul/attention kernel, numerical stability near boundary $\|x\| \to 1/\sqrt{c}$, exact Jacobian/curvature scaling).
   - Run:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "lianglongwu01/fused-mobius-transformer" --text "<stripped bare-operator summary>" --json > "$D453/interpose_hits.json"`
   - Check concrete convergences & obstructions against our active pillars:
     (a) **SpinorFlow / Loxo-Rel / S^2-S^3 LLG-BAOAB / Cayley-Möbius / Hopf lift** (conformal action of $\mathrm{PSL}(2,\mathbb{C}) \cong SO^+(1,3)$ on $S^2$ & hyperbolic $H^3$ vs Möbius gyrovectors!)
     (b) **SiliKernels / HoloSphere / Weft / SiliQuant** (fused GPU kernel tiling, boundary numerical precision, quantization on curved manifolds vs Euclidean SRAM fusion)
     (c) **math0 / quotient-lp / incentre / hyperbolic / exact-obstructions**
     (d) **Bayt al-Hikma** (historical spherical/stereographic/conformal geometry links, only if exact operator match — zero vocabulary smuggling!).
6. **T0 Provenance Harvest (`LPI-346`):**
   - Save a clean, thorough primary-source dossier to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/MOBIUS_PORTAL_DOSSIER.md` (with exact repo SHA, exact verbatim math equations, kernel architecture details, benchmark claims + caveats/gaps/bugs noticed, SOP-9 branches/PRs, SOP-10 author repos, SOP-18 links, SOP-19 interposition hits + concrete steelman hypotheses & falsifiable kill gates for `gpt-6.3-astra` follow-up).
   - Write a crisp `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/VIBE_NANO_MOBIUS_RECEIPT.md`.
   - Clean up `/dev/shm/mobius_portal_repo` and confirm `PYCACHE=0` in `$D453`.
