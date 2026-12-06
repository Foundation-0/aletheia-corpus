# Brief: formal-papers-excav

Role: Portal excavator, full-branch/PR repo auditor (`SOP-9`/`SOP-18`/`SOP-19`/`SOP-23`), and Lean formalization cartographer for two brand-new high-signal portals.

## Targets
1. `https://arxiv.org/html/2611.16433v1` (also check `/abs/2611.16433` if needed)
2. `https://github.com/google-deepmind/formal-papers` (actively being populated with a huge drop of formalized papers!)

## Tasks
1. **Paper Excavation (`2611.16433v1`):**
   - Fetch and read `https://arxiv.org/html/2611.16433v1` in full: title, authors, date, formalization pipeline/agent architecture, Lean version, verification/axiom/sorry/anti-cheating checks, benchmark results, failure modes, and depth-1 outbound links (`SOP-18`).
2. **Full Repo Excavation (`google-deepmind/formal-papers`, `SOP-9`/`SOP-10`/`SOP-23`):**
   - Run `gh repo view google-deepmind/formal-papers --json isPrivate,isArchived,licenseInfo,defaultBranchRef,description,pushedAt,stargazerCount`
   - Enumerate ALL branches, recent commit history, ALL open & recently merged PRs, `CONTRIBUTING.md`, `README.md`, CI workflows, and full top-level/paper directory tree (how many papers, which arXiv IDs/domains, Lean toolchain versions, Mathlib vs Pure-Init, custom axioms, `sorry` counts).
   - Inspect their verification harness / spec-checking / anti-vacuity discipline (if present) and compare directly against our `aletheia` Lean audit suite (`leanchecker --fresh`, `check_axioms_strict.py`, `R5` mutation/negative controls, `Foundation-0/aletheia-frontier-specs` `769/769 []`, `hbri-platos-key` `353/353 []`, `soko` `200/200 []`)!
   - **Zero-Drop `SOP-23` Audit:** Scan for concrete, verifiable bugs, vacuous specs, missing `leanchecker`/axiom guards, broken imports, or contribution opportunities (`CONTRIBUTING.md` external paper submission rules or bug fixes!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across our 7 pillars + `Foundation-0/bayt-al-hikma`.
   - Identify exact-operator synergies with:
     - Our **Meta Wave-2 Phase-2** (`~$62.85` remaining before Dec 9) Lean `4.36.0` theorem-harvest pipeline
     - Our **`hbri-platos-key`** (`353/353 []`) & **`aletheia-frontier-specs`** (`769/769 []`) formalizations
     - Potential upstream contributions to `google-deepmind/formal-papers` (`SOP-23`, local analysis only — DO NOT open any external PR/issue yet!).
4. **Disk-Backed Ledgers (`SOP-7` / `SOP-12`):**
   - Save full report to `$HOME/Projects/expedition/scratch/GDM_FORMAL_PAPERS_EXCAVATION.md`.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md`, `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, and append timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - If actionable external PR/issue candidates exist, append a short section to `$HOME/Projects/expedition/scratch/GDM_FORMAL_PAPERS_UPSTREAM_LEADS.md` (avoid write collisions with `upstream-pr-stage-w1` on `UPSTREAM_PR_QUEUE.md`).

## Constraints
- `$0.00` spend; read-only against GitHub (`0` pushes/PRs/issues); zero CAPTCHA bypass.
- Stay `<350K` context (`rg -n`, `<=120L` slices, shallow `git clone --depth=1 --filter=blob:none` if inspecting repo tree).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, paper count/Lean versions, top `SOP-19`/`SOP-23` hits) + `swarm_wait`.
