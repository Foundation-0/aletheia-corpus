# Brief: Excavate `1337isnot1337/solved-conjectures` & Author Graph for New Solves + Cross-Pollination (`LPI-351`)

CPU-only. ZERO GPU usage. ZERO `git push`. ZERO PRs opened on 3rd-party repos (read-only audit + draft contribution proposals locally per SOP-23!).

## Mission (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-26`)
1. **Find our last check baseline:** Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `scratch/` for the last recorded commit/date/PR check on `1337isnot1337/solved-conjectures`.
2. **Full-Repo, Non-Main Branch & Open-PR Excavation (`SOP-9`):**
   - Query `https://github.com/1337isnot1337/solved-conjectures` via `gh api` (read-only) for:
     - ALL commits since our last check (exact SHAs, dates, changed files, commit messages),
     - ALL non-`main` branches and their diffs vs `main`,
     - ALL open and recently merged PRs and issues.
   - Clone or fetch cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/solved-conjectures` (read-only mirror) so every new solve, Lean file, docstring, and paper/note is inspected at `T^0` (ZERO skimming!).
3. **Author-Graph Expansion (`SOP-10`, `SOP-18`):**
   - List ALL public repos (`isPrivate==false`) of `1337isnot1337` via `gh api users/1337isnot1337/repos --paginate` sorted by `pushed_at` descending.
   - Identify ANY newly created or updated public repos since our last check (exact repo name, `pushed_at`, language, non-main branches, open PRs, key files), plus outbound links (`LINK_DAG.json`).
4. **Lossless `T^0` Claim Harvest + Label-Stripped 7-Pillar Interposition (`SOP-19`, `SOP-26`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py harvest` on the extracted `T^0` solve summaries/files -> `T0_CLAIMS_LEDGER.jsonl` (`chmod 0644`).
   - Strip domain labels (`Stage A -> Stage B` bare operators: Erdős combinatorics/number theory, density/sieve/LP bounds, Schur/Gram/spectral operators, quotient/fiber obstructions, Lean 4 formalization techniques) and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across all 7 pillars (`INTERPOSE_HITS.json`).
5. **Cross-Pollination & Convergence Audit (`Law 5` + `SOP-23`):**
   - For EVERY new solve/repo found since last check:
     - Check exact-operator convergence with our work (`Foundation-0/math0`, `quotient-lp-bounds`, `Fiber-Unidentifiability Theorem`, `Portal 808` Zenodo `25580159` prime Gram/Sturm/Boolean Gauss, `EIM-1`, `SiliQuant`, `CrystalSpinor`).
     - Check whether any of our verified proofs/tools directly unlock open problems or improve/strengthen solves in `1337isnot1337`'s repos (and conversely what new techniques in her solves unlock our open Erdős/math/ML problems!).
     - Note any concrete, respectful, high-value contribution opportunities for `cartography/UPSTREAM_PR_QUEUE.md` (DO NOT push or open any 3rd-party PR/issue yet — PI sign-off required per SOP-23!).
6. **Update `frontier_portals.md` cleanly** with the Dec 25 delta entry (preserving `K-11` validity!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/`)
1. `SOLVED_CONJECTURES_DEC25_DELTA.md` (complete lossless inventory of every new solve, branch, PR, and updated author repo, plus exact-operator convergences & cross-pollination ideas).
2. `LINK_DAG.json`, `T0_CLAIMS_LEDGER.jsonl` (`0644`), `INTERPOSE_HITS.json`.
3. Concise receipt (`<=30 lines`) at `PORTAL_1337_DEC25_RECEIPT.md` with exact commit range, count of new solves/repos, top exact-operator convergences, and concrete cross-pollination recommendations.
