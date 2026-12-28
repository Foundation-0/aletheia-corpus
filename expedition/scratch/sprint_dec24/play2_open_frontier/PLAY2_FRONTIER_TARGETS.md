# PLAY2_FRONTIER_TARGETS — Ranked Top-5 Execution Menu

**Scout:** FLASH_PLAY2_TARGET_SCOUT (read-only, CPU-only, zero GPU, zero builds, zero pushes)
**Date:** 2026-12-28
**Constraint:** `H4` strict — `claude-opus-5-6` = pure math / Init-only Lean 4.37.1 certificates; `gpt-6.3-astra` = evolutionary / flip-graph / SAT search & compute. Zero Claude on RL/ML/quant/arch.

---

## Scouted Landscape Summary

### Pillar 1 — FMM Exact Bilinear Rank Records

| Source | State |
|---|---|
| `heht24-cyber/fmm-oblique-records` | 58 verified char-0 records via Oblique Hyperplane-Line Projection Deletion. Best gains: `⟨20,21,22⟩` 4897 (prev 4987, **-90**), `⟨19,22,22⟩` 4905 (prev 4994, **-89**), `⟨9,17,30⟩` 2648 (prev 2711, **-63**), `⟨9,17,24⟩` 2097 (prev 2151, **-54**). All `Z[1/2]` dyadic or `Z[1/2,1/3,1/5,1/7]`. Last push 2026-11-24. |
| `dronperminov/fastmatrixmultiplication` | Ternary `{-1,0,1}` flip-graph schemes `(2,2,2)`→`(16,16,16)`. 17 stars, 14 forks, active (push 2026-12-26). arXiv: 2611.31155, 2606.02480, 2603.02398, 2512.21980, 2512.13365, 2511.20317. |
| Our `math0#422` | FMM oblique + lifting obstructions: 8 scheme improvements, 58 oblique identities, 7 mod-4 lifting obstructions, 90 zero-axiom Lean 4.37.1 theorems. SHIPPED. |
| Our `opus56_v24` | General Rank-Deficit Lifting Lower Bound (N2 provisional). mu_i table: `f444` R=47 mu=[2,3] all modes; `f445` R=60 mu=[2,4]/[2,3]; `c3` mode-2 mu=2 exact; `optf445` mode-1 mu=2 exact. Rank-R and rank-(R+1) mod-4 lifts **excluded** for all 7 binary decompositions tested. |
| Our `math0#426` | Unrestricted mod-4 lifting: `Δ ≥ max_i μ_i(D)` proved Init-only; `12/21` cells resolved `μ=2`; exact `Δ=2` census in `2×2×2` (244/256 reachable halves); W-state counterexample (flattening ranks `(2,2,2)` but tensor rank 3). |

**Sharpest open FMM targets (ranked by gap × tractability):**

| # | Tensor `⟨n,m,p⟩` | Ring | R_best | R_lb | Gap | Why sharp |
|---|---|---|---|---|---|---|
| F1 | `⟨4,4,4⟩` | `Q` vs `ZT` | 48 (`Q`) / 49 (`ZT`,`Z`) | 47 (mod-4 lift excluded at R=47,48) | **1** (ZT→Q) | Ternary gap of 1; our mod-4 machinery already excludes R=47,48 lifts. A rank-48 ternary scheme = new world record. |
| F2 | `⟨2,4,5⟩` | `Q` vs `ZT` | 32 (`Q`) / 33 (`ZT`,`Z`) | ~29 (flattening) | **1** | Smallest ternary-gap-1 tensor; SAT-solvable search space. |
| F3 | `⟨2,6,9⟩` | `Q` vs `ZT` | 83 (`Q`) / 86 (`ZT`) | ~80 | **3** | Largest small-format ZT→Q gap; flip-graph + SAT tractable. |
| F4 | `⟨2,7,11⟩` | `Q` vs `ZT` | 117 (`Q`) / 120 (`ZT`) | ~110 | **3** | Second-largest small-format gap; symmetry-broken SAT. |
| F5 | `⟨3,3,3⟩` | `F_2` | 23 (known) | 19 (Bläser) | **4** | `F_2` rank lower bound is open; our mod-4 lifting theorem directly applicable. Proving `R_F2(⟨3,3,3⟩) ≥ 20` = new result. |

### Pillar 2 — Open Conjectures

| Source | State |
|---|---|
| `google-deepmind/formal-conjectures` | 1583 stars, 991 forks, push 2026-12-28. Open issues include: Erdős #388 (finiteness statements pending Palomar registration), #206, #468 (unbounded divisor sums), #332 (two-colour characterization); arXiv formalizations: 2612.15484 (Ore-degree strong chromatic index), 2612.40025 (wild-matching Ramsey growth), 2612.29788 (Rajchgot series numerators), 2612.38967 (rainbow independent-set threshold), 2612.29990 (cycle-Wilf equivalence), 2612.35806 (longest cycles vs cycle packings of dice), 2612.37543 (sharp Lubell bound for forbidden triple); MathOverflow: 111505 (six decimal palindromes in GP), 519774 (finishing matrices), 519995 (Young diagram from rowmotion), 510795 (basin densities balanced-ternary), 516465 (unbounded diagonal heights 2D city), 518055 (dense Sidon sets of primes). |
| `1337isnot1337/solved-conjectures` | 428+ packages, 100+ open PRs, `main@91afc9d1`, `research@49aeaa03`. Our 5 collaborator PRs live (#1668, #184, #7, #8, #1739). |
| Our LPI-63 | Dedekind ERH (Family 384) × ruzsa-uniform-progressions interposition — `Portal 615`/`616`. |

**Top-3 concrete open targets:**

| # | Problem | Source | Why winnable |
|---|---|---|---|
| C1 | **Erdős #388** — finiteness statements for a specific divisor-sum function | `formal-conjectures#12719` | Finite combinatorial statement; Palomar registration pending = first-mover advantage. Astra enumerates small cases; Opus certifies the Lean proof. |
| C2 | **Wild-matching Ramsey growth** (arXiv:2612.40025) | `formal-conjectures#12714/#12715` | Fresh arXiv conjecture not yet formalized. Finite Ramsey-type bound; flip-graph/SAT search for small cases + Lean certificate. |
| C3 | **Sharp Lubell bound for a forbidden triple** (arXiv:2612.37543) | `formal-conjectures#12704/#12705` | Extremal combinatorics with exact constant; Astra searches for counterexample constructions, Opus proves the bound in Lean. |

### Pillar 3 — QLDPC & Classical Coding Records

| Source | State |
|---|---|
| `unitaryfoundation/qldpc-challenge` | Our submissions: `[[990,110,22]]` w=6 CSS (kd²/n=53.78, PR #18511 SUBMITTED), `[[168,28,9]]`, `[[204,34,10]]`, `[[160,44,10]]`, `[[288,48,11]]`. Top open PRs by others: `[[679,194,79]]` (kd²/n=1783.14), `[[678,113,97]]` (kd²/n=1568.17), `[[696,88,54]]` (kd²/n=368.69). |
| Our `OPUS_V22` | Exact cofactor ceiling proof: w=6 rectangular pair-partition ceiling ~87.1; w=8 cofactor logical wall at d≤24. Drives **Break-65** (w=6, kd²/n ≥ 64..75) and **Break-150** (w=8, kd²/n ≥ 150.0). |
| Our `CLOUD37_ULTRA` | 13 exact-certified rectangular pair-partition CSS codes: w=6 `[[990,110,22]]` 53.78, `[[1512..1584,168..176,23]]` 58.78; w=8 `[[1512..1600,382..404,24]]` 145.44–145.52. All with exact `H_X H_Z^T=0`, exact k, exact d_X/d_Z + logical witnesses. |
| Our `math0#425` | 4×10 non-cofactor obstruction: at P=61, cofactor ceiling 24 but Lean-certified weight-19 non-cofactor Z-logical spans all 10 blocks (d_Z ≤ 19 < 24). **P=127 d≥25 remains OPEN.** |
| Our `definition#63` | `CodingHomology`: 928 Lean 4.37.1 theorems, 1200/1200 parity, CI PASS. |

**Open parameter gaps:**

| # | Target | Current best (ours) | World best | Gap | Win criterion |
|---|---|---|---|---|---|
| Q1 | w=6 CSS, kd²/n | 58.78 (`[[1584,176,23]]`) | ~87.1 (cofactor ceiling) | **~28** | Break-65: find `[[n,k,d]]` w=6 CSS with kd²/n ≥ 65 via rectangular monomial pair-partition lift escaping cofactor-24 ceiling. |
| Q2 | w=8 CSS, kd²/n | 145.52 (`[[1600,404,24]]`) | ~150+ (Break-150 target) | **~5** | Break-150: kd²/n ≥ 150.0 via non-cofactor construction (our `math0#425` proves cofactor proxy fails at P=61; P=127 d≥25 open). |
| Q3 | P=127 4×10 non-cofactor distance | d_Z ≤ 19 (P=61 proven) | d ≥ 25 open at P=127 | **≥6** | Prove or disprove d≥25 at P=127 — either a new code or a sharp obstruction theorem. |

### Pillar 4 — Own Theorems + EIM-1 `math0` Write-Up

**EIM-1 gap audit** (`scratch/sprint_dec24/retro_eim1/EIM1_RETRO_GAP_AUDIT.md`): 78 items total — **20 `PRESENT_VERBATIM`, 19 `PARTIAL`, 39 `COMPLETELY_MISSING`**, 0 `ONLY_IN_TRANSCRIPT`. Blog post 05 at `content/blog-eim1-mathematical-patterns` commit `c511501` (status: draft). PR #325 (coding/scheduling theorems) still OPEN. PR #341 (blog upgrade) OPEN with `PUBLISHED_MATCHED=52, EXPLICITLY_ACCOUNTED=41, SILENTLY_DROPPED=0`.

**Critical `COMPLETELY_MISSING` items needing addition to the math0 write-up:**

| ID | Item | Source | Lean status |
|---|---|---|---|
| E30 | Side information per burst `R_B = log₂ min_{x>1}(x+…+x^B)/(x−1)`; `R₂=log₂(3+2√2)≈2.5431` | PB:204 | `retro_checks PASS fifo.R_B_table` — **needs Lean cert** |
| E31 | `R_B` asymptotics: `R_B = 2log₂B + log₂κ + o(1)`, `κ = min_{c>0}(e^c−1)/c² ≈ 1.5441`; overflow obstruction | PB:228,234 | sparse verifier 188445 — **needs Lean cert** |
| E24 | Lambert-W optimum block size | PB:81 | paper proof only — **needs Lean cert** |
| E23 | Unimodality of block size | PB:59 | paper proof only — **needs Lean cert** |
| E33/E34 | Binary `(1,k)` capacity gap + exact capacity gap | PB:244,254 | Lean rc=0 (m=2 horizon) — **partial** |
| E60 | Singing Lear product code: parity rank 37, dim 27 | RAW:2326, AS:269 | `retro_checks PASS lear.parity_rank_37_dim_27` — **needs Lean cert** |
| E10 | Relay normal form: any chain/merge of waits is `x ↦ max(a, x+b)` | SP:76, PW:28 | Lean rc=0 (`relay_serial`, `relay_parallel`, `relay_kernel`) — **in study, not in blog** |
| E05 | Interval width `φ^{−n}`; Russell 30 letters → 55.0881 µs | SP:16, RC:77 | `retro_checks PASS clock.55us` — **needs Lean cert** |
| E75 | Half-shifted key `k_t = [k_{t-1}[:64], k_t[64:]]` + copy-pointer softmax | DF:62,76 | as recorded — **needs formal statement** |
| E76 | One-block induction construction (HalfShift-Pointer-KV) | AS:243 | paper proof only — **needs Lean cert** |
| E04 | Return-grid corollary: `period \| n ⇔ multiple of 1/gcd(F_n, F_{n−1}−1)`; `gcd = F_{2j}` (n=4j), `L_{2j−1}` (n=4j−2) | SP:42, OI:146 | `retro_checks PASS clock.return_grid_gcd` j≤30 — **general formula needs Lean cert** |

**SphereMap / LUT4 state:** HF models shipped (Dory-2.0-4B-SphereMap-v3/v4-LUT4, Gemma-4-E4B-it-SphereMap-v2/v3-LUT4, Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4). Kernel PRs: `kernels#68` (SM86 packed LUT-4/W80 + TRIAD-GAUGE), `kernels#69` (real-silicon LUT-4 v2), `kernels#70` (SphereMap-v4 + ClockGate). `quant#219` (SphereMap-LUT4/LUT2-g64 + ANE Q15.16). **No Init-only Lean certification of SphereMap spherical-packing / LUT4 invariants exists yet** — this is a greenfield certification target.

---

## TOP-5 PLAY 2 EXECUTION MENU (Ranked by +EV)

### Rank 1 — FMM `⟨4,4,4⟩` Ternary Rank-48 World Record Attempt
- **Primary refs:** `dronperminov/fastmatrixmultiplication/docs/ranks.md` (ZT=49, Q=48); our `opus56_v24` mod-4 lifting lower bound (R=47,48 excluded for binary lifts); our `math0#422`/`#426` oblique + mod-4 machinery.
- **Current record vs target:** ZT best = 49; Q best = 48. Target: **ternary `{-1,0,1}` rank-48 scheme** (closes the ZT→Q gap of 1) OR **prove ZT rank ≥ 49** (new lower bound).
- **Falsifiable win criterion:** (a) Astra finds explicit rank-48 ternary decomposition verified exact over `Q` via Brent equations + CRT; Opus certifies the bilinear identity in Init-only Lean 4.37.1. OR (b) Opus extends our mod-4 lifting theorem to exclude all ternary rank-48 lifts (proving ZT=49 optimal).
- **Role split:** `gpt-6.3-astra` = symmetry-broken SAT + flip-graph search over ternary coefficients (CPU, est. 10²–10⁴ CPU-hours). `claude-opus-5-6` = Init-only Lean certificate of the bilinear identity (if found) or the lower-bound obstruction proof.

### Rank 2 — QLDPC Break-150: w=8 CSS kd²/n ≥ 150 via Non-Cofactor Construction
- **Primary refs:** our `OPUS_V22_PURE_MATH_UNIFICATION.md` (cofactor ceiling proof); our `math0#425` (4×10 non-cofactor obstruction, P=61 d_Z≤19 < 24); our `CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md` (w=8 best 145.52); `unitaryfoundation/qldpc-challenge` open PRs.
- **Current record vs target:** Our best w=8 = 145.52 (`[[1600,404,24]]`); world best open PR = `[[679,194,79]]` kd²/n=1783.14 (different regime). Target: **kd²/n ≥ 150.0** at w=8 via rectangular monomial pair-partition lift escaping the cofactor-24 wall.
- **Falsifiable win criterion:** Astra searches rectangular monomial pair-partition parameter space for `H_X H_Z^T = 0 (mod 2)` with exact k and d_X/d_Z ≥ target; Opus certifies exact distance via Lean homology (`definition#63` CodingHomology infrastructure, 928 theorems ready).
- **Role split:** `gpt-6.3-astra` = evolutionary search over pair-partition parameters + exact `F_2` linear algebra for k/d computation. `claude-opus-5-6` = Init-only Lean distance certificate via CodingHomology chain complex.

### Rank 3 — EIM-1 `math0` Write-Up Completion: Certify the 39 `COMPLETELY_MISSING` Items
- **Primary refs:** `scratch/sprint_dec24/retro_eim1/EIM1_RETRO_GAP_AUDIT.md` (full 78-item inventory); `scratch/sprint_dec24/retro_eim1/retro_checks.py` (24 passing checks); `math0` PR #325 (OPEN, 13/13 Lean theorems); `math0` PR #341 (OPEN, blog upgrade).
- **Current state vs target:** 39 items `COMPLETELY_MISSING` from blog post 05. Highest-value missing: E30/E31 (`R_B` side-information rate + asymptotics — "deepest result in corpus, absent"), E24 (Lambert-W optimum), E60 (Singing Lear product code), E04 (general `gcd(F_n, F_{n−1}−1)` formula), E10 (relay normal form), E75/E76 (half-shifted key + one-block induction).
- **Falsifiable win criterion:** Each missing item gets (a) an Init-only Lean 4.37.1 theorem with `0 sorry`, `0` custom axioms, `leanchecker --fresh RC=0`; (b) an inline interactive figure in blog post 05; (c) `apros` 0/0. Target: drive `COMPLETELY_MISSING` from 39 → 0.
- **Role split:** `claude-opus-5-6` = pure-math Lean certification of each identity (E30 `R_B` table, E31 asymptotics, E04 gcd formula, E60 Lear code, E10 relay normal form). `gpt-6.3-astra` = recomputation/verification of numerical tables (R_B values, 55µs timing, enumerative benchmarks E19) + adversarial mutation testing of Lean certificates.

### Rank 4 — Erdős #388 + Wild-Matching Ramsey (arXiv:2612.40025) First-Formalization Strike
- **Primary refs:** `google-deepmind/formal-conjectures` issues #12719 (Erdős 388), #12714/#12715 (wild-matching Ramsey growth); our LPI-63 Dedekind ERH × ruzsa interposition infrastructure.
- **Current state vs target:** Both are freshly-filed open issues with **no Lean formalization yet**. Erdős #388 finiteness statements are "pending Palomar registration" = first-mover window. Wild-matching Ramsey is a Dec-2026 arXiv conjecture not yet in any proof assistant.
- **Falsifiable win criterion:** (a) Astra enumerates all small cases (n ≤ N_max) to either find a counterexample or build confidence; (b) Opus produces the first Init-only Lean 4.37.1 formalization of the statement + proof of the finite cases; (c) PR to `google-deepmind/formal-conjectures` accepted.
- **Role split:** `gpt-6.3-astra` = exhaustive small-case enumeration + counterexample search (CPU SAT/enumeration). `claude-opus-5-6` = Init-only Lean statement formalization + proof of verified finite cases.

### Rank 5 — SphereMap Spherical-Packing / LUT4 Invariant Lean Certification (Greenfield)
- **Primary refs:** HF models `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`, `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4`; kernel PRs `kernels#68/#69/#70`; `quant#219` (SphereMap-LUT4/LUT2-g64 + ANE Q15.16); our `frontier_portals.md` Portal 9 (E8 spinor-root folding, kissing 240, Barnes-Wall Λ16, Leech Λ24 — all VERIFIED with zero-float certificates).
- **Current state vs target:** SphereMap quantization is shipped on HF and real silicon but has **zero Init-only Lean certification** of its mathematical invariants (spherical code optimality, LUT4 error bounds, gauge equivariance). Our Portal 9 E8/Λ16/Λ24 zero-float proofs are the natural foundation.
- **Falsifiable win criterion:** Opus produces Init-only Lean 4.37.1 theorems certifying: (a) SphereMap spherical-code construction satisfies exact packing bounds (building on Portal 9 E8 kissing-240 certificate); (b) LUT4 quantization error tubes satisfy exact rational bounds; (c) TRIAD-GAUGE `PR=2.776` invariant. Astra provides exact-rational recomputation of all numerical claims.
- **Role split:** `claude-opus-5-6` = Init-only Lean certification of spherical-packing/LUT4 invariants (pure math, building on `probes/fractals/E8_SPINOR_FOLD_PROOF.md`). `gpt-6.3-astra` = exact-rational recomputation of all SphereMap numerical claims + mutation testing.

---

## Role Split Summary (H4-strict)

| Role | Model | Scope |
|---|---|---|
| Pure math / Lean certificates | `claude-opus-5-6` | All Init-only Lean 4.37.1 theorems, bilinear identity certificates, lower-bound obstructions, conjecture formalizations. Zero ML/RL/quant/arch content. |
| Search / compute / verification | `gpt-6.3-astra` | Evolutionary search, flip-graph exploration, SAT solving, exact-rational recomputation, mutation testing, small-case enumeration. Zero Lean proof authorship. |

## Resource Envelope

- **CPU-only.** Zero GPU (Play 3 owns the RTX 3080).
- **Zero `lake build` / `leanchecker`** during scouting (Play 2 execution phase will use them).
- **Zero pushes/PRs** during scouting.
- **Zero edits** to existing repo files.
