# Portal Excavation, Convergence & PR-Triage Brief: `evaccorp/marsmv4` (`LPI-369`)

**Scope:** Non-Claude (`H4`), CPU-only (ZERO GPU, ZERO `lake build`/Lean locks). Do NOT push or open any PR to `evaccorp/marsmv4` directly; stage verified findings and concrete PR candidate patches/plans locally for PI review.

**Output Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/`

## Mandatory Steps (SOP-9, 10, 16, 18, 19, 23, 27)
1. **Repo & Full-Branch / Open-PR Excavation (`SOP-9`):**
   - Inspect `https://github.com/evaccorp/marsmv4` via `gh api` (repo metadata, license, `CONTRIBUTING.md`, default branch, ALL non-default branches, ALL open & recently merged PRs, open issues, recent commits).
   - Shallow-clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/repo` (keep `WEIGHTS=0`: no `.safetensors`/`.bin`/`.pt`/`.gguf` weights downloaded!).
   - Read ALL core source files, docs/READMEs, scripts, kernels, benchmarks, and tests completely (no skimming — lossless T0).
2. **Author / Org-Graph & Nested-Link Excavation (`SOP-10`, `SOP-18`):**
   - Enumerate ALL public repos (`isPrivate==false`) under `evaccorp` and primary repo authors via `gh api`. Note sibling repos (e.g. earlier versions marsm v1/v2/v3, tools, datasets, papers, active branches).
   - Trace outbound public links (arXiv/Zenodo/HF/blogs/sibling repos) depth 1->2 without bypassing any auth/CAPTCHA.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`):**
   - Strip vocabulary labels to bare mathematical operators / mechanisms (Stage A -> B, Law 5, 0 smuggling).
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "evaccorp/marsmv4" --text "<bare operator summary>" --json > interpose_marsmv4.json`
   - Cross-check exact operators against our active tracks:
     - `Qwen4 MoE` Architecture Genesis (`scratch/sprint_dec24/qwen4_arch_genesis/FINDINGS.md`: `QH-EQN`, `WS-AMM`, `SR-FNN`),
     - `Dory 2.0-4B CrystalSpec v2` (`scratch/sprint_dec24/dory2_crystalspec_v2/DESIGN_SPEC_V2.md`),
     - `project-89/coherence-llm` (if already excavated in `scratch/sprint_dec24/portal_coherence_llm/`),
     - `Weft` / `SiliQuant` / `HoloSphere` / `Quotient-LP` / `Bayt al-Hikma` (`SOP-16`).
4. **SOP-27 Recursive Why-Peel (T1-T4 Sieve):**
   - Strip labels to exact operators, peel every core mechanism down to bedrock (separating prototype/capacity artifacts T1, basis/metric swaps T2, dual/quotient inversions T3, and certified bedrock/open boundaries T4).
   - Audit every quantitative claim, mathematical formula, numerical stability guard, complexity claim, or benchmark script in the repo.
5. **High-Value Contribution / PR Candidate Triage (`SOP-23`):**
   - Identify concrete bugs, numerical/mathematical defects, missing guards, performance wins, or verified algorithmic upgrades worth contributing back via PR to `evaccorp/marsmv4` (or sibling public `evaccorp` repos).
   - Verify each candidate on CPU (`3x` R4 `-I -B`, `-I -O -B`, `-I -B -W error` where applicable) and stage exact file:line locations + minimal verified diffs in `PR_CANDIDATES.md`.

## Deliverables (Required)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/EXCAVATION_MARSMV4.md` — full T0 anatomy, branch/PR/org-graph map, Stage A->B bare operators, SOP-19 interposition hits, SOP-27 Why-Peel, and exact convergence map to `QH-EQN`/`WS-AMM`/`SR-FNN`, `Dory CrystalSpec v2`, and our pillars.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/PR_CANDIDATES.md` — ranked concrete PR candidates with verified evidence, `CONTRIBUTING.md`/license check, and minimal diffs.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/FINDINGS.md` — compact `<=30L` summary with verbatim numbers/operators, top convergences, top PR candidates, and SHA-256 of deliverables.
