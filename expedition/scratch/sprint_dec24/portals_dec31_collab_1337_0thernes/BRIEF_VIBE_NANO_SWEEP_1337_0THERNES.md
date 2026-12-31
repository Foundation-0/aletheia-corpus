# Full Collaborator Convergence Sweep (SOP-9 / SOP-10 / SOP-18 / SOP-19): `1337isnot1337` & `0thernes`

You are a meticulous lossless research scout working in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_collab_1337_0thernes/`

## Mandatory Scope (Public Repos ONLY — `private == false`!)
1. **Enumerate ALL public repos** for BOTH GitHub users:
   - `1337isnot1337` (`gh api "users/1337isnot1337/repos?per_page=100&sort=pushed"`)
   - `0thernes` (`gh api "users/0thernes/repos?per_page=100&sort=pushed"`)
   Also check if either user has recent public activity / PRs authored on external repos or our org repos (`gh api "users/<u >/events/public?per_page=50"`).
2. **SOP-9 Non-`main` Branches & Open PRs Excavation (MANDATORY!):**
   - For EVERY public repo (especially repos pushed in the last 14 days, or any math/physics/ML/Lean/combinatorics/inference/spectral/number-theory repo):
     - List ALL branches (`gh api "repos/<owner>/<repo>/branches?per_page=100"`) and compare non-default branches vs default branch (`ahead_by`, recent commits).
     - List ALL open PRs (`gh api "repos/<owner>/<repo>/pulls?state=open&per_page=50"`) AND recently updated/merged PRs (`state=closed&sort=updated&direction=desc&per_page=15`), including PR bodies, review comments, and changed file lists!
     - List recent open issues (`state=open&sort=updated&per_page=20`) that contain new technical results, conjectures, or peer discussions.
3. **Deep Inspection of High-Signal New Work:**
   - Focus especially on NEW commits, branches, PRs, Lean proofs, manuscripts, scripts, and conjectures added or updated since Dec 27–31, 2026 (including `1337isnot1337/solved-conjectures` and ALL other repos of `1337isnot1337` and `0thernes`!).
   - Inspect actual file contents (READMEs, theorem statements, `.lean` files, `sorry`/axiom status, exact formulas, Python/Rust/C++ kernels) — ZERO title-memory skimming!
4. **SOP-19 Domain-Stripped Interposition:**
   - Strip surface vocabulary to bare mathematical/computational operators for the top NEW high-signal findings from each collaborator and run:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<Title>" --text "<bare operators + exact equations>" --json
     ```
   - Map exact convergences (Law-5 exact-operator transfer, ZERO vocabulary smuggling!) with our active pillars:
     - `Foundation-0/math0` (Witt carry / FMM / chiral group-ring canons / Hodge-Grothendieck / Langlands-KdV-Frobenius / Hume & metallic clocks / Glazer cubic surfaces / Erdős-Kleitman / Riesz / abelian-nonabelian obstructions),
     - `Foundation-0/physics0` & `Foundation-0/continuum` (polarizable vacuum / KK de Sitter / equilibrium-entropy / spectral geometry),
     - `[REDACTED_SECRET:private_org_ref]` & `Foundation-0/n0sys`,
     - `siliconcordat/weft` / `moissanite-labs/kernels` / `holosphere` / `SiliQuant`.
5. **Required Deliverables:**
   - Write full lossless dossier to `COLLAB_1337_0THERNES_DOSSIER.md` (with full repo inventory tables, branch/PR tables, verbatim theorem/formula extracts, SHA-256 of raw JSON dumps in `raw_t0/`, SOP-19 interposition hits, and concrete ranked high-EV next strikes — clearly flagging `H4`-clean pure math vs `H4`-restricted ML!).
   - Write a crisp `<=30`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_collab_1337_0thernes/COLLAB_SWEEP_RECEIPT.md`
     summarizing repo counts, newly updated repos/branches/open PRs for BOTH `1337isnot1337` and `0thernes`, top 5–8 exact-operator convergences, and dossier SHA-256!
