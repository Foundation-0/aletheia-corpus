# P708 / LPI-138 Portal Excavation: `anthropics/rattle` (Verification Synergies)

User request (2026-12-18): "a new different type of portal to explore: anthropics/rattle perhaps useful for our verification based work"

Apply the full Aletheia Method (Laws 1–5, SOP-9 full branches & open PRs, SOP-10 author graph, SOP-18 nested links, SOP-19 Turn-0 domain-stripped interposition, SOP-27 Why-Peel) thoroughly and honestly:

1. **Full Repo Excavation (`SOP-9` & `SOP-18`):**
   - Inspect `https://github.com/anthropics/rattle` via `gh repo view`, `gh api repos/anthropics/rattle/branches`, `gh pr list -R anthropics/rattle --state all --limit 50`, `gh issue list -R anthropics/rattle --state all --limit 50`, releases/tags, and commit history.
   - Clone `https://github.com/anthropics/rattle` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_rattle/repo` (keep inside `scratch/portal_rattle/`, never pollute `expedition/` git!).
   - Read the README, architecture/design docs, AND actual core source files + tests (no title-skimming — Law 4 & K-11!).
   - Enumerate outbound links (papers, companion tools, specs, issues, related repos) to depth 1->2 (`SOP-18`) and save the link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_rattle/link_dag.json`.
   - Check primary authors' public repos (`gh api users/<author>/repos?per_page=30`, `isPrivate==false`, `SOP-10`) for sibling verification/formal/analysis tools!
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` & Law 5 Stage A -> B):**
   - Strip all branding/domain vocabulary (Stage A) down to bare mathematical/systems operators (e.g., symbolic execution, SSA/CFG/IR, SMT/constraint solving, mutation/fuzzing, differential/metamorphic oracles, static taint/reachability, proof-carrying traces, soundness/completeness walls, etc. — strictly whatever the real source implements!).
   - Run:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "anthropics/rattle" --text "<domain-stripped operator summary>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_rattle/sop19_interpose.json`
   - Cross-check concrete typed operator transfers & obstructions against our verification stack (`aletheia-s168-velocity-engine` / `aletheia audit-check` / `mutate` / R4 parity / Lean 4 `leanchecker --fresh` / dual-oracle Python verification / `S102` / `math0` / `siliquant` / `Bayt al-Hikma`).
3. **SOP-27 Future-Back Inversion & Recursive "Why?" Peeling + Concrete Verification Proposals:**
   - Apply Future-Back Inversion + Recursive Why-Peeling (stopping at bedrock / zero marginal yield, Law 4 honesty).
   - Separate what `rattle` ACTUALLY does well for our verification workflows from hype or domain mismatch (Law 2 steelman + Law 4 honest scope!).
   - Produce 2–4 concrete, falsifiable engineering/verification experiments (with exact kill gates, zero smuggling) we can build or integrate into Aletheia's verification pipeline (e.g., if `rattle` is a binary/bytecode/SMT/fuzz/eval/property/formal tool, test it live on a tiny real artifact or check exact installation/runtime requirements without modifying global system state!).
   - Also check if `anthropics/rattle` has any open issues/bugs/gaps where we could contribute back (`SOP-23`, log only — do NOT open any PR on `anthropics/rattle` without explicit sign-off!).
4. **Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_rattle/`):**
   - `REPORT.md`: full structured portal report (metadata, branches/PRs/issues, architecture & exact code walkthrough, author graph, link DAG, SOP-19 interposition hits, Law 5 Stage A->B operators, SOP-27 Why-Peel, concrete integration/experiment proposals with kill gates, upstream opportunities).
   - `FINDINGS.md`: compact <=35L executive digest with exact claims, verbatim repo facts/stats, exact verification synergies & honest non-fits, top 3 concrete next actions, and SHA-256 of `REPORT.md` & `sop19_interpose.json`.
   - `sop19_interpose.json` & `link_dag.json`.
