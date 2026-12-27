You are executing a thorough SOP-9 + SOP-18 + SOP-19 portal excavation and cross-domain convergence sweep on TWO high-value math/formal-verification repositories:
1. `1337isnot1337/solved-conjectures`
2. `google-deepmind/formal-conjectures`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_excavation_conjectures_dec26`

Tasks:
1. **Full-Branch, Recent-Commit & Open-PR Excavation (`SOP-9`, `SOP-18`):**
   - Use `gh api` (read-only; NEVER modify either repo) to enumerate:
     - For `1337isnot1337/solved-conjectures`: default branch recent 30 commits (dates, messages, changed files), ALL non-`main` branches, ALL open PRs & recently merged PRs, and any newly added/solved conjectures since 2026-12-20 (plus check `1337isnot1337` public repos `isPrivate==false` for any new sibling repos per `SOP-10`!).
     - For `google-deepmind/formal-conjectures`: recent 40 commits on `main`, recently merged PRs & top open PRs (especially newly formalized Erdős problems, graph theory / independent sets / Taletskii / Turán / combinatorics, number theory / Fibonacci / golden ratio / Diophantine / Baker / Hurwitz, algebraic/left-distributive/Laver, discrete geometry / spherical designs / packing, spectral/polynomial/Faddeev-LeVerrier, and analysis/functional equations!).
2. **Stage A -> Stage B Label-Stripping & Turn-0 Interposition (`SOP-19`, Law 5):**
   - For the top 8-12 most significant new solves, open conjectures, or proof techniques discovered across BOTH repos, strip domain vocabulary (`Stage A`) to bare mathematical operators (`Stage B`) and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<bare operators + exact theorem statement>" --json`
   - Cross-check concrete typed exact-operator convergences against our active work:
     - Connected `k=4` Taletskii (`V_5–V_6` seam, exact Bernstein/LP certificates, independent-set / dominating-set inequalities)
     - Laver inverse limit & Drápal's homomorphism threshold (`x -> 2^c x`)
     - `EIM-1` (cubic preperiod `26/27`, return grid `g_n = gcd(U_n, U_{n-1}-1)`, burst matrix `R_B = log_2 rho(g'(A))`, Lear `C^\perp`, Vow `12641/14336`)
     - Spherical $t$-designs, covering density, golden-angle spiral obstructions, and `HASM` elasticity/equilibrium (`kL < pi`, `2x` Euler buckling)
     - `[REDACTED_SECRET:private_org_ref]` (continuum theory, Diophantine $\varphi$/$\pi$/$\sqrt{2}$ quotients, dissipative equilibrium)
     - `SiliQuant` / `SphereMap` / `CDQI` / `WD-CSD` (sphere packing, lattice codes, spectral bounds, exact-rational bounds, positive-real/Pick certificates)
     - `Bayt al-Ḥikma` (`SOP-16`)
3. **Actionable Top-5 Frontier Strike Ranking:**
   - Rank the top 5 highest-value open conjectures or convergence bridges that our team (specifically `claude-opus-5-6` pure-Lean / pure-math OR `gpt-6.3-astra`) can attack immediately for maximum breakthrough / upstream contribution value (including exact problem IDs, file paths, Lean signatures if present, why our existing machinery gives an unfair edge, and honest `N0`/`N1`/`N2` novelty tags + falsifiable kill gates).
4. **Deliverables in this directory:**
   - `CONJECTURES_EXCAVATION_REPORT.md` (full forensic report: commit/branch/PR inventory, bare-operator interposition hits, and top-5 ranked frontier strikes with exact URLs & Lean/math statements).
   - `FINDINGS.md` (strictly <= 30 lines: executive summary with exact counts, top-5 ranked opportunities, and file paths).

Keep `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`. Never clone huge histories (use `gh api` or `--depth 1` if needed).
