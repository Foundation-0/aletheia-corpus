# Brief: Full T0 Excavation of `https://github.com/Symbolia-Assurance/hybrid-cls-v2` (SOP-9, SOP-10, SOP-18, SOP-19)

Target directory for outputs: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/` (mkdir -p).
Output report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/PORTAL1_SYMBOLIA_HYBRID_CLS_V2.md`

## Mandatory Excavation Steps (NO SKIMMING — FULL T0!)
1. **Repo & Branch/PR Excavation (`SOP-9`):**
   - Inspect `Symbolia-Assurance/hybrid-cls-v2` via `gh repo view`, `gh api repos/Symbolia-Assurance/hybrid-cls-v2/branches`, `gh api repos/Symbolia-Assurance/hybrid-cls-v2/pulls?state=all`, `gh api repos/Symbolia-Assurance/hybrid-cls-v2/releases`, `gh api repos/Symbolia-Assurance/hybrid-cls-v2/issues?state=all`.
   - Shallow-clone to `/tmp/portal_hybrid_cls_v2` (including non-main branches if any exist!) and read EVERY key source file, theorem/proof/spec, verifier, benchmark, and README verbatim — extract exact equations, algorithms, invariants, constants, test results, and claims. Remove `/tmp/portal_hybrid_cls_v2` when done (or note path if needed).
2. **Author / Org Graph Expansion (`SOP-10`):**
   - List ALL public repos (`isPrivate==false`) of org `Symbolia-Assurance` and its primary commit authors/contributors! Note any sibling repos, tools, datasets, or prior versions (`hybrid-cls-v1` etc.).
3. **Nested Links (`SOP-18`):**
   - Extract all outbound paper/blog/doc/HF links inside the repo (depth 1 -> 2, public only, never bypass CAPTCHAs) and log the link DAG.
4. **Domain-Stripped Bare Operators + Interposition (`SOP-19` & Law 5):**
   - Strip all domain/marketing labels (Stage A -> B) to raw mathematical/algorithmic primitives (exact equations, bounds, obstructions, complexity, formal verification artifacts).
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Symbolia-Assurance/hybrid-cls-v2" --text "<bare-operator summary>" --json` and record the top pillar hits and exact-operator transfers OR obstructions!
   - Flag any testable exact-Z/Q or formal/ML convergence with our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`, `continuum`, `definition`, `Aletheia`, `Bayt al-Hikma`).
5. **Write Full Report + <=25L Executive Summary Header:** Put a sharp <=25L header at the top of `PORTAL1_SYMBOLIA_HYBRID_CLS_V2.md` followed by complete T0 verbatim equations, file paths/commits, branch/PR/org inventory, interposition hits, and concrete convergence / why-peel hooks. Print SHA-256 of the report at exit.
