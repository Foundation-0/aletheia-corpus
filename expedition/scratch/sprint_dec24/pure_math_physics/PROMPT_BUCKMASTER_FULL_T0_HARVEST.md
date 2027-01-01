# Task: Full Raw T0 Harvest of All Tristan Buckmaster Navier-Stokes Portals & Background Files (SOP-9, SOP-10, SOP-18, SOP-19, LPI-346)

## 1. Mandatory Inputs & Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` BEFORE using `hf` commands.
- Workspace root for this harvest: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0` (create it).
- **Disk hygiene:** Check `df -h [REDACTED_SECRET:unix_home_path]` first. Inspect total sizes of `tristanbuckmaster/navier-stokes-certificate` on Hugging Face BEFORE downloading binary files! Download ALL text/code/TeX/Markdown/JSON/YAML/CSV/Julia/Python/Lean/audit/README/manifest files unconditionally; for large binary certificate blobs (`>500 MB`), download headers/metadata/small-sample slices OR download only if total size fits comfortably (`<10 GB` with plenty of free disk), and explicitly log exact file list & sizes of every file in the HF dataset!

## 2. Portals to Excavate to Complete Raw T0 Exhaustion
1. **GitHub Author Graph (`SOP-10`):**
   - `gh repo list tristanbuckmaster --limit 100 --json name,isPrivate,description,pushedAt,defaultBranchRef,url` (public only).
   - For EVERY Navier-Stokes / fluid / certificate / computer-assisted-proof repo (definitely including):
     - `https://github.com/tristanbuckmaster/navier-stokes`
     - `https://github.com/tristanbuckmaster/navier-stokes-certificate-audit`
     - `https://github.com/tristanbuckmaster/navier-stokes-certificate-julia`
     - plus any sibling public repos found in `tristanbuckmaster`!
   - Enumerate ALL branches (`git branch -r` / `gh api repos/tristanbuckmaster/<repo>/branches`) and ALL open/recent PRs (`gh pr list -R tristanbuckmaster/<repo> --state all --limit 20`) (`SOP-9`), plus issues/releases!
   - Clone each repo (`--depth 1` or full if small; fetch non-default branches if any exist!) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos/<repo>`.
2. **Hugging Face Dataset (`tristanbuckmaster/navier-stokes-certificate`):**
   - Enumerate EVERY file and size in `tristanbuckmaster/navier-stokes-certificate` (and check `tristanbuckmaster` user's full HF profile for any sibling datasets/models/spaces per `SOP-18`!).
   - Download README, metadata, scripts, manifests, and all non-massive certificate/parameter/background files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/hf_certificate/`. Record exact total size and per-file breakdown.
3. **Mastodon Thread (`SOP-18`):**
   - Fetch `https://mastodon.social/@tristanbuckmaster/117883185303731119` (via Mastodon public JSON API `https://mastodon.social/api/v1/statuses/117883185303731119` and `.../context`!) to get the full thread, replies, technical clarifications, and all outbound links!
4. **Full Raw T0 Technical Anatomy Extraction (Zero Summarization Smearing):**
   Read the ACTUAL source files (TeX manuscript, background notes, appendices, Julia code, audit code, certificate schema, OpenAI/Alpöge/Buckmaster notes if present) and extract verbatim into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/BUCKMASTER_T0_DEEP_ANATOMY.md`:
   - **What EXACT PDE / theorem is proved** (3D Euler? 3D Navier-Stokes? Self-similar blowup? Non-uniqueness? Instability? Regularity? Exact function spaces, regularity exponents, boundary/decay conditions, parameters!).
   - **Exact mathematical architecture of the proof:**
     - What ansatz / profile (`U`, `W`, self-similar / axisymmetric / swirl / vortex ring / shear / etc.)?
     - What linearised operator `L` and what exact coercive / spectral / resolvent / barrier / weighted energy estimate closes the nonlinear perturbation?
     - What EXACT basis functions (Chebyshev, Legendre, Fourier, rational, Laguerre, radial-angular, etc.), truncation orders, and interval-arithmetic (`Arb` / `Arblib.jl` / `IntervalArithmetic.jl` / `FLINT` / `Ball`) libraries are used?
     - What EXACT certificate data sits inside `tristanbuckmaster/navier-stokes-certificate` (exact file formats, dimensions, bit precision, verified defect tolerances, spectral gap / coercivity constants, residual bounds)?
     - What does `navier-stokes-certificate-audit` check vs what does `navier-stokes-certificate-julia` check vs what is in `navier-stokes` (paper / Lean / scripts / background files)?
   - **What our earlier `vibe_swarm_ultra_headliner_buckmaster_why_peel` (`Foundation-0/continuum#114`) MISSED or approximated** compared to the actual raw T0 files! (Be brutally honest — this is Law 1 + SOP-26!)
   - **Run `SOP-19` Domain-Stripped Interposition:** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Buckmaster Navier-Stokes Full T0 Background & Certificate" --text "..." --json` and save output to `SOP19_INTERPOSITION.json`.
   - **Run `LPI-346` T0 harvest check** if `scripts/lossless_coverage_gate.py` applies, and check if `julia` or `flint`/`arb` is installed on this host (can we actually RUN part or all of the audit/Julia verifier or extract exact rational bounds locally?!).

## 3. Output Receipt
Write a crisp receipt (`<=35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/T0_HARVEST_RECEIPT.md` listing:
- Exact repos, branches, PRs, HF files (counts & sizes), and Mastodon thread statuses harvested
- Exact PDE/theorem proved and core mathematical operators/constants (verbatim from T0!)
- Exact gaps in our previous `continuum#114` relative to raw T0
- Top 5 concrete, highest-leverage scientific/engineering/formalisation breakthroughs newly unlocked by having the REAL raw T0 background & certificate files right now in the remaining 4 hours of 2026!
