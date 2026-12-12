VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green PR on Foundation-0/rigid-realizations (branch feat/exact-krawczyk-3d-laman-stiffness) advancing the repository's open real-realization frontier (inspecting its current Results Table first to target an genuinely open 2D n>=10/11 or 3D minimally rigid graph) with a fast C11 + exact-Q (fractions.Fraction / interval Krawczyk-Newton) verifier certifying strictly real, non-singular, pairwise-disjoint bar-length realizations (zero float trust!), plus an exact-Q local-to-global stiffness gap / Jacobian conditioning audit distinguishing real-root collapse cusps from robust realization basins.
WHY_FRONTIER_ULTRA: Finding rational bar-length assignments for minimally rigid planar/3D frameworks that push known real-realization lower bounds (or certify full reality of open graphs in the repository's table) while producing zero-float Krawczyk interval proofs of distinctness and non-singularity requires frontier real algebraic geometry, rigidity theory, and high-throughput C11 numerical-plus-exact engineering.
ANTI_ROTE_CONFIRMATION: Zero re-verification of already-closed graphs; targets an explicitly open entry (or higher-vertex / 3D frontier graph) from the repository's Results Table, producing new certified rational bar-length instances, exact-Q Krawczyk distinctness proofs, honest obstruction bounds where reality stalls, and ASan/UBSan-clean C11.

# Astra Ultra Build 36 (Tangential Frontier — Real Algebraic Geometry & Structural Rigidity): Exact-$\mathbb{Q}$ Krawczyk Real-Realization Frontier & Rigidity Stiffness Margins in `Foundation-0/rigid-realizations`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/rigid-realizations-upper-endpoint`
**Git Branch:** `feat/exact-krawczyk-3d-laman-stiffness` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B36_TANGENTIAL_RIGID_REALIZATIONS_DEC12.md`

## Scientific Context & Objective
Inspect `README.md` (especially the **Results Table**!), `NOTE.md`, `scripts/`, `tests/`, and `.github/workflows/` first to see which graphs (`L136`, `L344`, `L880`, 3D graphs, etc.) are ALREADY closed vs STILL OPEN! Do NOT waste effort redoing already-solved rows — target an **explicitly OPEN frontier row** (or the next open higher-vertex planar Laman graph / 3D minimally rigid framework beyond what is already closed in `README.md`).

### Part 1 — Advancing an Open Real-Realization Frontier With Zero-Float Krawczyk Certification
1. Select the highest-value **open** graph(s) in `Foundation-0/rigid-realizations` (e.g., improving a partial real-count record toward the complex realization bound on an open 10+/11-vertex 2D Laman graph or 7+/8-vertex 3D minimally rigid Geiringer graph, using Henneberg-II / coupler-curve / slack-targeted local bar-length perturbation $\mathcal{R}_{\mathrm{split}}$ search!).
2. Build a fast **C11 multi-start homotopy / Newton / bar-length evolutionary explorer** (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean) to discover rational squared bar-length vectors $\ell^2 \in \mathbb{Q}_{>0}^{|E|}$ maximizing the number of distinct real realizations modulo rigid motions (`SE(2)` or `SE(3)`).
3. Pair the C11 explorer with an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval verifier** (`fractions.Fraction` rational interval arithmetic):
   - For every claimed real realization $x^{(r)}$, verify exact Krawczyk contraction $K(B_r) \subset \operatorname{int}(B_r)$ over exact rational boxes $B_r$, proving simultaneously:
     1. Exact existence of a true real root $x_*^{(r)} \in B_r$ satisfying $\|p_i - p_j\|^2 = \ell_{ij}^2$ exactly;
     2. Exact non-singularity ($\det J(x) \ne 0$ everywhere in $B_r$ — strictly infinitesimally rigid!);
     3. Exact pairwise disjointness ($B_r \cap B_{r'} = \emptyset$ modulo reflection/rigid gauge fixing for all $r \ne r'$ — zero double-counting!).
4. Report the exact new certified real-realization count vs prior literature / repo record (and if a target graph hits a real-discriminant cusp wall below its complex bound, characterize that exact algebraic cusp obstruction honestly!).

### Part 2 — Exact-$\mathbb{Q}$ Rigidity Stiffness Margin & Local-to-Global Transfer
1. For the certified realizations (and a modular 2D/3D benchmark family), compute exact rational lower bounds on the non-trivial stiffness gap $\lambda_{\min}^+(R^\top R)$ (mod rigid motions) via exact-$\mathbb{Q}$ Sylvester-inertia / LDL certificates and test whether **upper-endpoint local-to-global stiffness patching** (`(M_loc I - K_loc) K_loc >= 0`) bounds global stiffness from local rigid cells (reporting both exact wins and honest obstructions on non-rigid/floppy-adjacent boundary configurations!).
2. Keep all new files cleanly isolated under a dedicated study directory (e.g. `studies/krawczyk_frontier/` — follow existing repo layout without breaking `SHA256SUMS` or existing `tests/`!).

## Hard Engineering, Resource & Hygiene Constraints
- **Time & Resource Budget:** Target completion in **15–20 minutes**. CPU-only (`CUDA_VISIBLE_DEVICES=""`), **strictly `< 750 MiB` peak RSS**, `WEIGHTS=0`.
- **Verification Discipline (R1–R5):** Independent zero-float exact-$\mathbb{Q}$ Krawczyk verifier (`fractions.Fraction`), tested across `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s in verification logic); strict C11 + ASan/UBSan clean; run existing repo tests so CI stays 100% green.
- **PR & Writing Discipline:**
  - Commit cleanly on `feat/exact-krawczyk-3d-laman-stiffness`, push to `origin`, and open **1 clean PR** on `Foundation-0/rigid-realizations`.
  - Write PR description & docs in clean, direct technical prose (British spelling where natural, dense causal exposition, zero hype intros, **ZERO internal IDs** like `B36`/`LPI-*`/`SOP-*`/`Track S*`/`AUDIT-*`, **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**, **ZERO secrets**).
- **Required Compact Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B36_TANGENTIAL_RIGID_REALIZATIONS_DEC12.md` (`<= 35` lines): exact PR URL, commit SHA, target graph(s), prior record vs new exact-$\mathbb{Q}$ Krawczyk-certified real realization count, stiffness-margin / local-to-global verdicts (wins & obstructions), C11 throughput/RSS, CI status, and bare-form takeaway.
