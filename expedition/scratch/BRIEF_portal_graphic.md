# Brief: Deep Portal Excavation — terrorproforma/GraPHIC

**Role:** Portal Excavator (`portal-graphic`)
**Target Portal:** `https://github.com/terrorproforma/GraPHIC`
**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_GRAPHIC_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_GRAPHIC.json`

## Objectives (Full Aletheia Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Repo & GitHub Deep Excavation (SOP-9, SOP-10, SOP-18):**
   - Verify `isPrivate==false`, license, default branch, commit count, stars/forks, CI status.
   - Enumerate ALL branches, open/closed PRs, and issues via `gh api` / `gh pr list` / `gh issue list`.
   - Clone into `/tmp/portal_graphic` (do NOT clone inside `$HOME/Projects/expedition/`). Inspect full directory tree, core code, math/algorithms, tests, benchmarks, README, docs, papers, and dependencies.
   - Scan author `terrorproforma`'s public GitHub repos (`isPrivate==false`) and check Hugging Face (`terrorproforma` or linked handles) for sibling portals/datasets/models (SOP-10/18).
   - Trace outbound nested links (depth 1->2: papers, arXiv, blogs, related repos, datasets; cycle-safe, public-only, no CAPTCHA bypass). Save link DAG in report.
2. **A->B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
   - Document the portal's claims, architecture, and exact mathematical/algorithmic operators on its own terms first (zero vocabulary smuggling, zero numerology).
   - Identify strengths, edge cases, prototype friction vs real mathematical obstructions, potential bugs/unverified assumptions, and Law-2b rescue-vs-refusal opportunities.
   - Strip domain labels (Stage A -> Stage B) into coordinate-/unit-free primitives (graph operators, message passing, compression, spectral/gauge/hypergraph/packing/transport/quantization/kernel invariants).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "terrorproforma/GraPHIC" --text "<domain-stripped primitives + exact operators>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_GRAPHIC.json"`
   - Cross-check hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma` SOP-16) AND active HALO / Blackwell `sm_120` / Meta VLM / Lean `4.36.0` vectors.
   - Separate genuine **exact-operator bridges** (typed maps/obstructions) from **Law-5 false-bridge rejects** (mere vocabulary echoes).
4. **Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`):**
   - Propose concrete falsifiable experiments (with kill gates, controls, and compute tier: local CPU / Lean / Brev `sm_120` / Modal / Baseten / Meta).
   - Note any concrete `SOP-23` upstream PR/issue opportunities (respecting license & `CONTRIBUTING.md`).

## Constraints
- Stay `<250K` context (`rg -n`, `<=120L` slices, no unbounded dumps).
- Do NOT touch GPU or load large ML models (`K-06`). Do NOT write secrets or leak host paths in public-facing drafts.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_GRAPHIC_EXCAVATION.md`.
- Clean up `/tmp/portal_graphic` when done.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, short SHA-256, core primitive, top bridges/rejects, and top action) AND `swarm_wait(since=6255)` in the same turn.
