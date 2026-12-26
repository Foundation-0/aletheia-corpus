# Portal 2 Full-Repo Excavation & Turn-0 Interposition: FloatingPragma/observer-patch-holography

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/`. Create the directory if needed.

## Mission (Aletheia Laws 1-5, SOP-9, SOP-10, SOP-16, SOP-18, SOP-19, SOP-23)
1. **Full-Repo, Branch & Open-PR Excavation (SOP-9, Anti-Skim K-11):**
   - Shallow-clone or fetch `https://github.com/FloatingPragma/observer-patch-holography` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo` (and clean up `.git` objects only if huge; keep readable tree).
   - Enumerate ALL branches (`git branch -a` / `gh api repos/FloatingPragma/observer-patch-holography/branches`), open/recent PRs (`gh pr list -R FloatingPragma/observer-patch-holography --state all --limit 20`), open issues, releases, and commit history.
   - Read ALL substantive files (papers/PDFs/LaTeX/Markdown, Lean/Coq/Python/math scripts, proofs, tests, docs) — do NOT skim just README.md!
   - If the repo contains executable verification scripts or Lean proofs, test/verify them locally (read-only, under `python3 -I -B`, bounded RAM/time, zero `__pycache__`).
2. **Author Graph & Nested Links (SOP-10 & SOP-18):**
   - Scan `FloatingPragma`'s public GitHub repos (`gh repo list FloatingPragma --json name,description,isPrivate,updatedAt,url --limit 50`, strictly `isPrivate==false`), plus any outbound links (arXiv/papers/blogs/HF/related repos, depth 1->2, cycle-safe, public only). Save to `link_dag.json`.
3. **Domain-Stripped Operator Extraction & Rigorous Audit (Laws 2, 3, 5):**
   - Steelman first! Extract exact definitions, axioms, equations, physical/mathematical structures, claimed derivations, and any hidden assumptions, gaps, vacuity risks, or subtle bugs (`SOP-23` upstream contribution opportunities).
   - Classify domain honestly (theoretical physics / quantum gravity / holography / math / ML — explicitly flag `H4` status).
4. **Turn-0 Interposition (SOP-16 & SOP-19):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "FloatingPragma/observer-patch-holography" --text "<stripped operator summary + verbatim equations>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/sop19_interpose.json`
   - Cross-check hits against ALL Aletheia pillars AND specifically `Foundation-0/{continuum,gravity,fractals,physics0,math0,incentre-lattices,bayt-al-hikma}` + `Moissanite-Labs` + `aska-physical` (check open PRs too per `SOP-9`, e.g. our recent 9 physics PRs!).
   - Distinguish genuine exact-operator transfers/obstructions from surface vocabulary overlap.
5. **High-Leverage Next Strikes:**
   - Propose 2-4 concrete, falsifiable frontier strikes (e.g., exact mathematical/physical theorem verification or repair, Lean 4 formalization, counterexample/obstruction test, cross-pollination braid with `Foundation-0/{continuum,gravity,fractals,physics0}`, or upstream PR fix) with explicit kill gates and optimal model (`claude-fable-5-2` if extreme frontier non-RL physics/foundations, `gpt-6.3-astra` if pure math, `qwen4-max`/`deepseek-v4-pro`).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/FINDINGS.md` (**strictly <=35 lines**: repo overview, branches/PRs/author repos, domain + H4 flag, verbatim core equations/axioms, audit findings/gaps, top 3 exact-operator convergences, top 2-3 falsifiable frontier strikes + kill gates, and `REPORT.md` path)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/sop19_interpose.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/link_dag.json`

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
