# External Peer Excavation Brief: `github.com/jbrukh/thomasse-path-conjecture` (Aletheia Method, Laws 1–5)

## Target Portal
- Repository: `https://github.com/jbrukh/thomasse-path-conjecture` (author `jbrukh`)
- Output report: `$HOME/Projects/expedition/verification/reports/PORTAL_THOMASSE_PATH_CONJECTURE_DEC06.md`
- Output concise receipt (`<= 18` lines!): `$HOME/Projects/expedition/scratch/THOMASSE_PORTAL_RECEIPT.md`
- Working scratch dir: `$HOME/Projects/expedition/scratch/portal_thomasse/`

## Strict Guardrails
- `$0.00` spend, lightweight CPU (`<400 MiB` RAM, NO heavy PyTorch/GPU loads, `PYTHONDONTWRITEBYTECODE=1`).
- If the repo contains Lean files, wrap any `lake build` or `$HOME/.local/bin/leanchecker --fresh` call inside `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`!
- Do NOT open any 3rd-party PRs or issues on `jbrukh/thomasse-path-conjecture` (`SOP-23` requires PI sign-off; log any real bugs/proof fixes in `cartography/UPSTREAM_PR_QUEUE.md`!).
- Do NOT edit `AGENTS.md`, plugin files, or active `caelis`/`sgq4`/`halo` files.

## Exact Excavation Protocol (Laws 1–5 + SOPs 9, 10, 16, 18, 19, 22)
1. **Full Repo, Branch & Open-PR Excavation (`SOP-9`, `SOP-18`):**
   - Inspect `jbrukh/thomasse-path-conjecture` via `gh api` / shallow clone into `$HOME/Projects/expedition/scratch/portal_thomasse/repo/`: metadata, license (`spdx_id` — check quarantine if `null`/AGPL!), ALL non-`main` branches, ALL open PRs & issues, commit history, directory tree, README, papers/notes, Lean/Coq/Python/C++/SAT code, and outbound links (`LINK_DAG.json`).
   - Run `SOP-10` Author-Graph Expansion: scan `jbrukh`'s public repos (`isPrivate==false`, `gh api users/jbrukh/repos`) for adjacent graph-theory / Lean / math / verification / AI-math portals!
2. **Independent Exact Verification & Adversarial Tomography (`Laws 2, 3, 4`):**
   - Identify the exact mathematical statement of Thomassé's Path Conjecture / main theorem(s) claimed in the repo (strip hype -> exact quantifiers, base cases, hypotheses, axioms!).
   - If Lean 4 / Coq / formal proofs are present: check `lean-toolchain`, `sorry` count, `#print axioms` (exact `propext` / `Classical.choice` / `Quot.sound` / custom axioms!), check for vacuity / tautological hypotheses / misstated conjecture definitions ("check passed, checked something other than the claim"!), and run `$HOME/.local/bin/leanchecker --fresh` if compatible!
   - If Python/SAT/computational search/proof code is present: write a compact independent `0`-shared-code exact Python oracle (`$HOME/Projects/expedition/scratch/portal_thomasse/oracle_verify.py`, tested `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) to verify the core combinatorial/graph-theoretic claims or find minimal counterexamples / missing edge cases!
   - Assign honest `N0`/`N1`/`N2` novelty tags + exact scope + any bugs/vacuities/tightenings found.
3. **Stage A -> Stage B Operator Stripping & Turn-0 Interposition (`Law 5`, `SOP-19`, `SOP-16`, `SOP-22`):**
   - Strip domain labels to raw exact operators (directed paths/tournaments/minimum out-degree/regularity/obstructions/SAT-to-Lean certificates) and run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "jbrukh/thomasse-path-conjecture" --text "<stripped operator summary>" --json`
   - Cross-check specifically against our active pillars: `Foundation-0/math0` / `ground0` (exact graph/combinatorial Lean `4.36.0` proofs), `SiliGoedel-Qwen4` (if license is Apache-2.0/MIT & clean non-vacuous Lean!), `Bayt al-Ḥikma`, `Caelis` / `Continuum`, and `PC-WSC` / `OptiFab`.
   - Identify top `U-1..U-5` unlock / braiding opportunities (`EV/cost`).
4. **Disk-Backed Ledgers & Concise Receipt:**
   - Write full detailed report to `$HOME/Projects/expedition/verification/reports/PORTAL_THOMASSE_PATH_CONJECTURE_DEC06.md` (with verbatim theorems, axiom audit, `0`-shared-code oracle output, `jbrukh` author-graph table, and cross-org transfers).
   - Write a crisp **`<= 18`-line** executive receipt to `$HOME/Projects/expedition/scratch/THOMASSE_PORTAL_RECEIPT.md` containing: repo commit SHA + license, exact verdict (`VERIFIED` / `PARTIAL` / `VACUOUS` / `COUNTEREXAMPLE`), Lean/axiom/oracle stats, author-graph highlights, top cross-org transfer/unlock, and report SHA-256.
   - Update `cartography/frontier_portals.md` and `verification/AUDIT_LOG.md` (verify via `$HOME/.local/bin/aletheia audit-check`).
