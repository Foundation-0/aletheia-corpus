# Brief: ASTRA_PLAY2_FMM_TERNARY_444 (Play 2 Rank 1 — Open-Frontier Fast Matrix Multiplication World-Record Search)

You are launching **Play 2 Wave 1 — Rank 1**: a genuine, zero-handwaving **Fast Matrix Multiplication (FMM) exact bilinear rank world-record search** targeting open gaps over the ternary ring `ZT = {-1, 0, 1}`, integers `Z`, and rationals `Q`.

## Workspace & Output Root
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/`
- Ship-ready deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/`
- Final report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/ASTRA_PLAY2_FMM_REPORT.md`
- **RESOURCE DISCIPLINE:** Do NOT invoke `lake` / `lean` / `leanchecker` (another worker holds Lean pool slot 1). Use CPU (multi-threaded C++/C with `<= 6` threads so host load stays healthy; check `free -h` / keep RAM strictly `< 6 GiB`). If GPU CUDA flip-graph search genuinely helps, wrap GPU execution with `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.

## Required Primary Reconnaissance First (NO Guessing Current World Records!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/PLAY2_FRONTIER_TARGETS.md` (Pillar 1 + Rank 1).
2. Inspect our existing local FMM work (`math0#422`, `math0#426`, `opus56_v24`, and any local clones/notes under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` mentioning `fmm`, `dronperminov`, `heht24-cyber`, or `ranks.md`).
3. Fetch the latest live world-record tables (read-only via `gh api` or shallow clone to `/tmp` — NEVER edit or push to 3rd-party repos!) from:
   - `dronperminov/fastmatrixmultiplication` (especially `docs/ranks.md`, `schemes/`, and existing `⟨4,4,4⟩` ZT=49, `⟨3,4,5⟩`, `⟨3,5,5⟩`, `⟨4,4,5⟩`, `⟨4,5,5⟩`, `⟨3,4,6⟩`, `⟨3,3,6⟩`, `⟨2,5,5⟩`, etc.!)
   - `heht24-cyber/fmm-oblique-records` (exact char-0 table & oblique deletion records)
   - Verify the exact current world record `R_best(ZT)`, `R_best(Z)`, `R_best(Q)`, and `R_best(F_2)` for every target BEFORE searching!

## Mission: Beat a Genuine Open World Record (OR Discover a Tight New Exact Structural Obstruction!)

### Primary Target A: `⟨4,4,4⟩` Ternary `{-1,0,1}` Rank-48 (Current Record: `ZT = 49`, `Q = 48`, `F_2 = 47`)
Pursue TWO complementary exact attack vectors using fast compiled C++/Rust/OpenMP search:
1. **Ternary Flip-Graph + Plus/Reduce Search from `ZT = 49` -> `48`:**
   - Implement exact ternary flip-graph exploration (`flip`, `plus`, `reduce`, `split`, rank-reducing collinearity / zero-column merges, and oblique hyperplane-line projection deletion moves!) directly on `⟨4,4,4⟩` rank-49 ternary schemes from `dronperminov/fastmatrixmultiplication` (plus randomized perturbations, simulated annealing / tabu / OpenEvolve-style island pool with diversity archive!).
2. **Exact Char-0 `R = 48` -> Ternary Gauge-Rescaling & Lifting Attack + Mod-4 Lifting Filter:**
   - Obtain the known exact `⟨4,4,4⟩` rank-48 rational/half-integer scheme (e.g., AlphaEvolve / published `R=48` char-0 scheme if present in `dronperminov` or `heht24-cyber` or our local scratch!).
   - Analyze its exact denominator structure, `GL_4 × GL_4 × GL_4` gauge equivalence classes, and attempt exact unimodular / diagonal / monomial / sparse change-of-basis transformations `(P, Q, R)` that clear non-ternary denominators into `{-1, 0, 1}`!
   - Also test lifting `F_2` rank-47 and rank-48 schemes using our `math0#426` mod-4 lifting obstruction `μ_i(D)` to filter out provably unliftable binary seeds instantly and focus search exclusively on `μ_i = 0` liftable seeds!

### Secondary Target B: Tight Open `ZT > Q` or Small-Tensor `Z/ZT/F_2` Gaps (High-Velocity Record Harvest!)
In parallel (or immediately if `⟨4,4,4⟩` resists within budget), systematically sweep the **sharpest small/medium open gaps** in `dronperminov/fastmatrixmultiplication/docs/ranks.md` (where `ZT > Q` or `R_best(ZT)` / `R_best(Z)` / `R_best(Q)` / `R_best(F_2)` is tight and within `R <= 80`, e.g., `⟨3,4,5⟩`, `⟨3,4,6⟩`, `⟨3,5,5⟩`, `⟨4,4,5⟩`, `⟨2,6,6⟩`, `⟨3,3,7⟩`, `⟨2,5,6⟩`, `⟨4,5,5⟩`, etc.) using:
- Multi-island ternary flip-graph search with `reduce` / `plus` / `split` + oblique deletion + automorphism-group symmetry breaking (`S_3` tensor transpose + `GL` sparsity minimization),
- Checking whether ANY known `heht24-cyber/fmm-oblique-records` char-0 improvement can be reduced to **ternary `{-1,0,1}`** or **strictly lower rank**!

## Zero-Compromise Verification Oracle (Law 3 — ZERO Floats!)
Every single candidate bilinear scheme `(U, V, W)` of shape `(R, n*m), (R, m*p), (R, p*n)` MUST pass a **completely independent, zero-shared-code exact Python `int` / `fractions.Fraction` Brent-equation verifier**:
$$\sum_{r=1}^{R} U_{r,(i,j)} V_{r,(k,l)} W_{r,(m,n)} = \delta_{jk}\delta_{lm}\delta_{ni} \quad \forall i,j,k,l,m,n$$
- Verify coefficient set strictly (`{-1, 0, 1}` for `ZT`, `Z` for integer, exact `Fraction` for `Q`, `mod 2` for `F_2`).
- Cross-check on 100 random exact integer matrix pairs `(A, B)` AND full symbolic/exact Brent-tensor identity check (100% exhaustive, ZERO sampling!).
- Cross-check against the LIVE upstream record table (`dronperminov` + `heht24-cyber` + Sedoglavic/FMM literature) so we NEVER falsely claim a pre-existing record as new (`Law 4` `N0`/`N1`/`N2` honesty!).

## Deliverables Required
1. Clean deliverable directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/`:
   - `src/` (compiled C++ fast flip-graph + oblique + gauge search engine, plus zero-shared-code exact Python Brent verifier, plus Lean-export emitter that outputs any verified new record as an exact Lean 4.37.1 tensor certificate skeleton for our pure-math verifier!)
   - `schemes/` (every verified improved or structurally diagnostic scheme in standard JSON/txt format)
   - `results/` (search telemetry, exact record comparison table vs live upstream `ranks.md`, mod-4 obstruction statistics, negative-result logs if a target resisted!)
   - `tests/` (CPU-only tests passing 100% under `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s in `src/`)
   - `README.md` & `RESULTS.md` (`apros --dupes --strict` `0/0`, ZERO em dashes, ZERO internal IDs, ZERO `[REDACTED_SECRET:unix_home_path]` paths)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, `0` `__pycache__`).
2. Concise, exact report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/ASTRA_PLAY2_FMM_REPORT.md` detailing:
   - Exact list of any **NEW WORLD RECORDS** found (with exact ring, old record + upstream source, new rank, exact Brent-verifier SHA-256, and Lean certificate export path!), OR
   - Exact structural obstructions / flip-graph plateau telemetry discovered on `⟨4,4,4⟩` ZT=49 -> 48 & adjacent targets (including exact gauge/denominator obstructions on char-0 R=48 -> ZT so our pure-math prover can attempt a formal lower-bound / lifting obstruction theorem!).
