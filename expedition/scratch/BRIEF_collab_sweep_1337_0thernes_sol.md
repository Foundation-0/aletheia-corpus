# Mission: Deep Fresh Math Portal Sweep — `1337isnot1337` (`solved-conjectures` + public graph) & `0thernes`

## Scope & Constraints (`codex` `gpt-6.2-sol`, `high` effort)
- `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `THIRD_PARTY_PRS=0`, `SPEND_USD=0`, `WEIGHTS=0`.
- **DO NOT edit `cartography/frontier_portals.md` or `PI_IDEAS_LEDGER.md`** (another worker `erdos-converge` is concurrently active — write ONLY to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_sweep_1337_0thernes_receipt.txt` to guarantee zero file races!).
- Follow `SOP-9` (enumerate ALL non-`main` branches & open PRs), `SOP-10` (enumerate ALL public repos `isPrivate==false` of both `1337isnot1337` and `0thernes`), `K-11` (anti-skim full-text reads of top new solves — NEVER summarize from titles alone!), and `SOP-19` (bare-operator interposition via `portal_ingest_interpose.py`).

## Step-by-Step Procedure
1. **Load Existing State Baseline:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/collaborator_portals_state.json` to see what `1337isnot1337` commits/solves were already scanned in Collab Pulse 4.
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/ERDOS_OPEN_INDEX.json` (via a short Python helper) so you can cross-match every solve by `1337isnot1337` and `0thernes` directly against the live `608` open Erdős problem numbers!
2. **Full Sweep of `1337isnot1337` (Focus on `1337isnot1337/solved-conjectures` + Author Graph):**
   - List all public repos of `1337isnot1337` (`gh repo list 1337isnot1337 --visibility public --limit 100 --json name,url,pushedAt,description,defaultBranchRef,isArchived`).
   - On `1337isnot1337/solved-conjectures`:
     - Inspect recent commits since our last watermark (last ~50 commits via `gh api`), all non-`main` branches, and all open PRs (note any open PRs or reviews relevant to our work).
     - Identify ALL **newly added solves** (especially Erdős problems, lattice/geometry, number theory, combinatorics, additive/extremal, polynomials, Lean 4 formalizations).
     - Also check `1337isnot1337`'s other recently pushed public math repos (`pushedAt` recent) for new solves/branches/PRs.
3. **Full Sweep of `0thernes` (Complete Public Author Graph):**
   - List ALL public repos of GitHub user `0thernes` (`gh repo list 0thernes --visibility public --limit 100 --json name,url,pushedAt,description,defaultBranchRef,isArchived`).
   - For every active math / formal-proof / conjecture repo under `0thernes`:
     - Inspect recent commits, directory trees, non-`main` branches, and open PRs (`SOP-9`).
     - Identify ALL solved conjectures, Erdős problems, Lean 4 theorems, exact-arithmetic proofs, and open sibling problems!
4. **`K-11` Anti-Skim Full-Text Excavation + Bare-Operator Extraction:**
   - For the **top 8–12 newest / highest-leverage solves** across `1337isnot1337` and `0thernes` (prioritizing Erdős problems, lattice geometry, covering systems, binomial/$p$-adic, Sidon/additive/extremal, polynomials, and anything with reusable exact-operator lemmas!):
     - Fetch and read the actual proof files (`README.md`, `.lean`, `.tex`, `.py`, proof notes via `gh api repos/<owner>/<repo>/contents/...` — no huge clones needed; if you clone anything to `$HOME/.cache/aletheia-work/`, delete it via `shutil.rmtree` before finishing!).
     - Extract:
       (a) Exact theorem statement & Erdős problem number (if any),
       (b) Bare mathematical operator / proof engine (`Stage A -> Stage B`: what EXACT trick/invariant/obstruction made the proof work — e.g. specific LP dual, modular residue sieve, lattice projection, generating function, polynomial identity, carrying/valuation bound, algebraic construction?),
       (c) **Reusable Weapon for Our Wave 2 `gpt-6.3-astra --thinking ultra` Strikes:** What *still-OPEN* Erdős problems or sibling conjectures can be attacked immediately by combining their brand-new technique with our `Foundation-0/*` exact-operator arsenal?
       (d) Any **improvements, sharpenings, generalizations, or bug/edge-case catches** we could eventually contribute back (NOTE: `THIRD_PARTY_PRS=0`, log ONLY as held candidates, do NOT open any 3rd-party PR!).
5. **Turn-0 7-Pillar Interposition (`SOP-19`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json` on the top 3–5 bare-operator clusters harvested from `1337isnot1337` and `0thernes` (do NOT pass `--rag-db`).
6. **Produce Deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/COLLAB_SWEEP_1337_0THERNES.json`:
     Structured JSON containing `1337isnot1337` delta + `0thernes` full repo graph, `newly_solved_erdos_numbers` (Law-4 exclusion list!), `reusable_operators`, `high_ev_open_sibling_targets`, `interposition_hits`, and `held_contribution_ideas`.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/COLLAB_SWEEP_1337_0THERNES.md`:
     Clean, dense technical report ready to be consumed directly by BOTH `erdos-converge` (`gemini-4-neon-xhigh`) and Wave 2 `gpt-6.3-astra --thinking ultra`!
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_sweep_1337_0thernes_receipt.txt` (`<=22L`):
     `REPOS_1337`, `NEW_SOLVES_1337`, `REPOS_0THERNES`, `SOLVES_0THERNES`, `NEW_ERDOS_SOLVED_NUMBERS`, `FULL_TEXT_READS`, `TOP_REUSABLE_OPERATORS`, `TOP_OPEN_SIBLING_TARGETS`, `INTERPOSE_HITS`, `MD_PATH`, `JSON_PATH`, `HYGIENE=PASS`, `CLEANUP_OK=YES`, `PYCACHE=0`.
