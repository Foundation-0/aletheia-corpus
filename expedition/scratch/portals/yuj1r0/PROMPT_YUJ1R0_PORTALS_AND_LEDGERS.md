# LPI-202/203/204 Ledger Updates + Full Excavation of `yuj1r0` Portals (`SOP-9/10/18/19`)

## Part 1 — Persist `LPI-202`, `LPI-203`, `LPI-204` Across Ledgers (`SOP-12`)
Under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
1. `cartography/PI_INBOX.jsonl`: append 3 valid JSONL records (`2026-12-20T08:57:37Z`, `status: "ACTIVE"`):
   - `LPI-202`: Approved Option B for `google-deepmind/formal-conjectures` (`Wikipedia/ModularityConjecture.lean` fix), explicitly preserving authorship of prior PRs `#5519` and `#10567` if superseded.
   - `LPI-203`: Updated model/CLI routing policy — Codex strictly for fast cheap work (`gpt-6.1-terra`) or top-tier frontier (`gpt-6.3-astra`), no `gpt-6.2-sol`; mid-tier waterfall strictly in order: (1) `vibe/mistral-5-0-nano`, (2) `glm-5.3-flash` (`commandcode` and `opencode`), (3) `hy4-flash` (`opencode`).
   - `LPI-204`: New GitHub portal cluster `yuj1r0/{murph-conjecture, claude-conjecture-01, tractacus5152}` + `SOP-9`/`SOP-10` full author-graph/branch/PR excavation & `SOP-19` domain-stripped interposition.
2. `cartography/PI_IDEAS_LEDGER.md`: record `LPI-202`, `LPI-203`, `LPI-204` (`ALIVE`) cleanly.
3. `cartography/MODEL_CAPABILITY_ATLAS.md`: add concise §11 documenting `LPI-203` exact Codex (`6.1-terra` cheap / `6.3-astra` frontier; retire `6.2-sol` from mid-tier) + mid-tier waterfall (`mistral-5-0-nano` -> `glm-5.3-flash` on `commandcode`/`opencode` -> `hy4-flash` on `opencode`).

## Part 2 — Excavate `yuj1r0` Portal Cluster (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/` (read-only analysis only; do NOT modify any upstream repo).
1. **`SOP-10` Author-Graph Expansion:** List ALL public repos (`isPrivate == false`) of GitHub user `yuj1r0` via `gh api users/yuj1r0/repos?per_page=100` (name, description, language, updated_at, stars, default_branch).
2. **`SOP-9` Full-Branch & Open-PR Enumeration:** For ALL THREE target repos:
   - `yuj1r0/murph-conjecture`
   - `yuj1r0/claude-conjecture-01`
   - `yuj1r0/tractacus5152`
   enumerate ALL branches (including non-`main`), ALL open/recent PRs, ALL open issues, and full file trees!
3. **Deep Own-Terms Read (`Laws 1 & 5`):** Read the READMEs, core theorem/conjecture statements, Lean/Python/LaTeX files (shallow clone `--depth=5` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/<repo>` if small, else `gh api` raw files), and extract for EACH of the 3 repos:
   - Exact mathematical claim / conjecture / construction / theorem (verbatim formula or statement, NO skim!),
   - Current verification status (Lean? sorry count? Python? numerical? informal proof? open gap or sharpenable bound or potential counterexample?),
   - **Stage A -> B Bare Operator (`Law 5`):** Strip labels to the bare mathematical operator!
4. **Turn-0 Domain-Stripped Interposition (`SOP-19`):** Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<portal>" --text "<bare operator summary>" --json` for the cluster (save full JSON output to `scratch/portals/yuj1r0/interpose_yuj1r0.json`) and note the top exact-operator hits across our 7 pillars!
5. Log a crisp 3-line summary into `cartography/frontier_portals.md`.

Write a `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/RECEIPT_YUJ1R0_PORTALS.md` covering:
- `LPI-202/203/204` ledger update status,
- `yuj1r0` public repo count & notable sibling repos (`SOP-10`),
- Per-repo breakdown of `murph-conjecture`, `claude-conjecture-01`, `tractacus5152` (exact statement, branches/PRs, formalization/sorry status, bare operator, top `SOP-19` interposition hit, and #1 actionable research/proof/refutation strike!).
