# Portal Excavation, Convergence & PR-Triage Brief: `project-89/coherence-llm` (`LPI-368`)

**Scope:** Non-Claude (`H4`), CPU-only (ZERO GPU, ZERO `lake build`/Lean locks). Do NOT push or open any PR to `project-89/coherence-llm` directly; stage verified findings and concrete PR candidate patches/plans locally for PI review.

**Output Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/`

## Mandatory Steps (SOP-9, 10, 16, 18, 19, 23, 27)
1. **Repo & Full-Branch / Open-PR Excavation (`SOP-9`):**
   - Inspect `https://github.com/project-89/coherence-llm` via `gh api` (repo metadata, license, `CONTRIBUTING.md`, default branch, ALL non-default branches, ALL open & recently merged PRs, open issues, recent commits).
   - Shallow-clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/repo` (keep `WEIGHTS=0`: no `.safetensors`/`.bin`/`.pt`/`.gguf` weights downloaded!).
   - Read ALL core source files, papers/docs/READMEs, scripts, benchmarks, and tests completely (no skimming — lossless T0).
2. **Author / Org-Graph & Nested-Link Excavation (`SOP-10`, `SOP-18`):**
   - Enumerate ALL public repos (`isPrivate==false`) under `project-89` and primary repo authors via `gh api`. Note sibling repos, tools, datasets, or active branches relevant to our work.
   - Trace outbound public links (arXiv/Zenodo/HF/blogs/sibling repos) depth 1->2 without bypassing any auth/CAPTCHA.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`):**
   - Strip vocabulary labels to bare mathematical operators / mechanisms (Stage A -> B, Law 5, 0 smuggling).
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "project-89/coherence-llm" --text "<bare operator summary>" --json > interpose_coherence_llm.json`
   - Cross-check exact operators against our active tracks:
     - `Dory 2.0-4B CrystalSpec v2` (looped attention/GDP `O`-projection stability, EB-damped clipping, contracting Lyapunov `< 0`, KV>=Q8, self-speculation `k=1->4`),
     - `Qwen4 MoE` Architecture Genesis (`scratch/sprint_dec24/qwen4_arch_genesis/`, recreating the 2017 Transformer leap),
     - `Weft` / `SiliQuant` / `HoloSphere` / `Quotient-LP` / `Bayt al-Hikma` (`SOP-16`).
4. **SOP-27 Recursive Why-Peel (T1-T4 Sieve):**
   - Why does the mechanism in `coherence-llm` work (or fail)? Strip vocabulary to exact operators, peel down to bedrock (explicitly separating prototype artifacts T1, basis/metric swaps T2, dual/quotient inversions T3, and certified bedrock/open boundaries T4).
   - Audit every quantitative claim, formula, numerical guard, statistical null, or code path in the repo.
5. **High-Value Contribution / PR Candidate Triage (`SOP-23`):**
   - Identify concrete, high-impact bugs, numerical/mathematical defects, missing guards, performance wins, or verified theoretical/algorithmic upgrades worth contributing back via PR to `project-89/coherence-llm`.
   - For each candidate, run CPU-only exact/unit verification (3x R4 `-I -B`, `-I -O -B`, `-I -B -W error` where applicable) proving the bug/improvement cleanly on real repo code. Rank top 1-3 PR candidates with exact file:line locations and minimal proof-of-concept diffs in `PR_CANDIDATES.md`.

## Deliverables (Required)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/EXCAVATION_COHERENCE_LLM.md` — full T0 anatomy, branch/PR/org-graph map, Stage A->B bare operators, SOP-19 interposition hits, SOP-27 Why-Peel, and exact convergence map to our active tracks (especially `Qwen4 MoE` Architecture Genesis and `Dory CrystalSpec v2`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/PR_CANDIDATES.md` — ranked concrete PR candidates with verified evidence, `CONTRIBUTING.md`/license check, and minimal diffs.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/FINDINGS.md` — compact `<=30L` summary with verbatim numbers/operators, top convergences, top PR candidates, and SHA-256 of deliverables.
