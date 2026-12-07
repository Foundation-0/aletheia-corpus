# Brief: openmath-results-excav

Role: Full-repo mathematical portal excavator (`SOP-9`/`SOP-10`/`SOP-18`/`SOP-19`/`SOP-23`) auditing `https://github.com/kolinhuang0427/open-math-results` (PI note: "multiple valuable results in this").

## Targets
- `https://github.com/kolinhuang0427/open-math-results`
- Author graph (`SOP-10`): check `kolinhuang0427`'s other public repos (`isPrivate==false`) for companion verifiers/Lean/datasets!

## Tasks
1. **Full-Branch & Complete Tree Excavation (`SOP-9` / `SOP-18`):**
   - Run `gh repo view kolinhuang0427/open-math-results --json isPrivate,isArchived,licenseInfo,defaultBranchRef,description,pushedAt,stargazerCount`
   - Enumerate ALL branches, recent commits, open/closed PRs, issues, README, papers/proofs/code/Lean/Coq files (shallow clone `--depth=1` into `$HOME/Projects/expedition/worktrees/open_math_results_ro` for inspection).
   - Catalog EVERY mathematical result in the repository: statement, proof method (human/AI/Lean/symbolic/numerical), verification status (exact formal proof vs informal LaTeX vs numerical), `sorry`/axiom/gap audit, and exact novelty/prior-art notes (`Law 4`).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Strip labels (`Stage A`) and run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across all 7 pillars (`math0`/`quotient-lp`/`incentre`/`point-charges`/`S102`/`aletheia-frontier-specs`/`bayt-al-hikma` `SOP-16`, plus `HBRI`/`Packed24`/`FlowCut`/`R1..R13`).
   - Identify the highest-value results to:
     (a) cross-pollinate into our exact-operator theorems/experiments (`SOP-22`),
     (b) formally verify in Pure-`Init` Lean `4.36.0` (e.g. via Meta Wave-2 Phase-2 or our Lean verifier!),
     (c) contribute back as clean fixes/formalizations/gap closures (`SOP-23`, local read-only ONLY — 0 pushes/PRs!).
3. **Disk-Backed Report & Ledgers (`SOP-7` / `SOP-12`):**
   - Save comprehensive catalog & exact-operator map to `$HOME/Projects/expedition/scratch/OPEN_MATH_RESULTS_EXCAVATION.md`.
   - Update `cartography/frontier_portals.md`, `cartography/EXPERIMENTATION_QUEUE.md`, and append timestamped Preregistration Amendment + SHA-256 to `verification/AUDIT_LOG.md`.

## Constraints
- `$0.00` spend; read-only against GitHub (`0` pushes/PRs); zero CAPTCHA bypass; stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, exact count of results cataloged, top mathematical/formalization/SOP-23 hits) + `swarm_wait`.
