# Brief: FLASH_PLAY2_TARGET_SCOUT (Read-Only Open-Frontier Target Scouting for Play 2)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

**STRICT RESOURCE RULE:** CPU-only, READ-ONLY scouting (ZERO GPU usage, ZERO `lake build` / `leanchecker`, ZERO pushes/PRs, ZERO edits to existing repo files!). Our Play 3 GPU prototype is currently running on RTX 3080; your job is purely to scout and rank the highest-+EV **genuinely open frontier targets** so Play 2 launches with zero wasted motion the moment Play 3 finishes.

## Output File
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/PLAY2_FRONTIER_TARGETS.md`

## Four Frontier Pillars to Scout & Rank (Primary Files + Public Read-Only `gh` Checks)

### Pillar 1: Fast Matrix Multiplication (FMM) Exact Bilinear Rank Records
- Check any existing local harvests in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` mentioning `fmm-oblique-records`, `fastmatrixmultiplication`, `heht24-cyber`, or `dronperminov`, AND query public GitHub repos `heht24-cyber/fmm-oblique-records` and `dronperminov/fastmatrixmultiplication` (read-only via `gh api` / `gh repo view`).
- Identify the **top 3–5 sharpest tractable open FMM tensor targets** `<n, m, p>` over $\mathbb{F}_2$ and $\mathbb{Z}/\mathbb{Q}$ (exact current best known rank $R_{\text{best}}$, known lower bound $R_{\text{lb}}$, gap $R_{\text{best}} - R_{\text{lb}}$, tensor size, symmetry group, and exact verification schema) where a paired `gpt-6.3-astra` evolutionary/flip-graph/SAT search + `claude-opus-5-6` `Init`-only Lean 4.37.1 bilinear identity certificate could genuinely attempt a **new world record** (or prove a sharp new obstruction/lower bound!).

### Pillar 2: Open Conjectures (`google-deepmind/formal-conjectures`, Erdős, Discrete Geometry, Palomar)
- Check existing local harvests in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` and `cartography/frontier_portals.md` / `cartography/PI_IDEAS_LEDGER.md` for `formal-conjectures`, `solved-conjectures`, `jacobbudnitz`, `palomar`, `openai/math` Dec 25 papers, and Erdős / discrete-geometry open problems.
- Also run a quick read-only check on `google-deepmind/formal-conjectures` open issues / recent commits (since Dec 2026) to see concrete open statements that have NOT been solved yet.
- Select the **top 3 concrete, finite/algebraic/combinatorial open problems or record-tightening bounds** where `claude-opus-5-6` (`Init`-only Lean 4.37.1) + `gpt-6.3-astra` search can attempt a genuine new theorem, counterexample, or strict bound tightening (NOT textbook re-formalizations!).

### Pillar 3: QLDPC & Classical Coding Record Search
- Check our recent Unitary Foundation QLDPC challenge work and `CodingHomology` / `Foundation-0/math0` / `cartography/PI_IDEAS_LEDGER.md` to see our current best verified `[[n, k, d]]` QLDPC codes and open parameter gaps where a new search + exact Lean homology/distance verifier can beat existing records.

### Pillar 4: Certifying Our Own Original Theorems + Missing `EIM-1` `math0` Write-Up
- Check the exact current state of:
  1. **`EIM-1` write-up/blog post on `Foundation-0/math0`** (check existing `math0` repo branches/PRs/files and `scratch/sprint_dec24/retro_eim1/` to see what is already published vs what new bronze-dial / Q1-Q9 / binary-signal / continuum findings still need to be added to the `math0` write-up!).
  2. **Original theorems ready for `Init`-only Lean 4.37.1 certification** (`SphereMap` exact spherical packing / LUT4 invariants, `EIM-1` Q1-Q9 exact algebraic identities `g_n = gcd(U_n, U_{n-1}-1)` / Lear dual code / `R_B`, and `Equilibrium` / quotient-time theorems).

## Deliverable Format (`PLAY2_FRONTIER_TARGETS.md`)
Produce a crisp, ranked **Top-5 Play 2 Execution Menu** with exact primary file/repo references, current record vs target, falsifiable win criterion, and exact role split (`claude-opus-5-6` pure math/Lean vs `gpt-6.3-astra` search/compute, strictly obeying `H4`!).
