You are executing **Stage 2A of `LPI-297`**: a live field test of our newly built deterministic algebraic pattern matcher (**`aletheia alg-sieve`** from `Foundation-0/aletheia#170`, branch `feat/alg-sieve-deterministic-matcher`) on the **28 new solves in `1337isnot1337/solved-conjectures`** (`HEAD 28328e858`, cloned at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/`).

PI goal: *"look at the new solves in 1337isnot1337/solved-conjectures since we last check and apply it to our efforts, look for convergences across our work - some erdos related work there likely is very relevant. this will be a good test for our new pattern matching tool"*

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/`

### Step 1: Set up `aletheia alg-sieve` from `feat/alg-sieve-deterministic-matcher`
- The new `aletheia alg-sieve` lives on branch `feat/alg-sieve-deterministic-matcher` (commit `6690715`) of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`.
- Create a clean temporary git worktree (or extract cleanly) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/wt_aletheia_fieldtest` on `feat/alg-sieve-deterministic-matcher` (READ-ONLY — do NOT edit `aletheia` repo files, and remove the temporary worktree cleanly before finishing!).
- Verify `PYTHONPATH=... python3 -B -m aletheia alg-sieve --self-test` passes (`42/42` C11 self-tests). Check `schemas/alg_sieve_v1.schema.json` and `docs/ALG_SIEVE.md` so your JSON catalogs conform 100% to the schema!

### Step 2: Extract Faithful Exact-Integer Algebraic Objects from `1337isnot1337/solved-conjectures`
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/NEW_SOLVES_INVENTORY.json` and inspect the ACTUAL Lean 4 / proof files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/` (including non-`main` branches like `review/tutte-growth-sequences-1222` and `review/planar-distance-moments` if relevant!).
- Extract **exact integer objects** (`poly`, `sym_matrix`, `sequence` — ZERO fabricated numbers; cite exact file:line in `repo/` for EVERY object!) from EVERY new solve that naturally yields one, targeting **20 to 35 objects** across:
  - **Erdős solves**: `#616` (extremal transversal/hypergraph counts / lower-bound `3/16` construction), `#361` ($F(N,t)=\lfloor N/q\rfloor+q-2$ extremal sequence), `#554` (odd-cycle Ramsey sequence), `#1192` (quadratic-energy polynomial / graph Laplacian / adjacency matrix), `#1194` (perfect difference set / Singer cyclic sequence $q^2+q+1$), `#404` (factorial sum sequence), `#357` (greedy sequence), `#158`, `#301`, `#120`, `#761`, `square-modulus` (#2787).
  - **Non-Erdős solves**: `rainbow-7-cycle` (`#2791`, `C_7` adjacency/characteristic polynomial!), `Nordhaus-Gaddum-equality` (`#2773`, extremal graph matrix), `Weetman finiteness` (`#2793`, locally strongly regular graph adjacency matrices), `Bell-Skandera` (`#2796`, Kazhdan-Lusztig / immanant / characteristic polynomial), `Betetermin FCC/BCC cold-spot` (`#2775`, FCC & BCC lattice Gram matrices!), `Cosimple zonotope` (`#2777`, zonotope Gram/combinatorial sequence), `Dukes revstack` (`#2779`, interlacing polynomial/sequence), `Sagan-Wilson` (`#2780`, plactic sequence), `Jalan-Moshkovitz` (`#2790`, Walsh-Hadamard / Boolean Fourier matrix), `AFKK disproof` (`#2786`, counterexample Boolean/matrix object), `binary Sidon codes`, `permutation-group-expanders` (`#2798`, small Cayley adjacency matrix), `Tutte growth sequences` (branch `review/tutte-growth-sequences-1222`).
- ALSO note explicitly which of the 28 solves could **NOT** be faithfully encoded into `{poly, sym_matrix, sequence}` (and WHY — this is gold for our Tool Audit!).

### Step 3: Build Comparison Reference Catalogs & Run `aletheia alg-sieve` (`B = 100,000`, `seed = 42`)
- Load our existing **36 modern + 14 historical Bayt al-Ḥikma objects** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/MERGED_ALGEBRAIC_OBJECTS.json` (inspect its exact JSON schema first!).
- ALSO extract **8–12 exact integer objects** from our own recent **`Foundation-0/math0` & `Foundation-0/continuum`** work (check local repos under `[REDACTED_SECRET:unix_home_path]/Projects/math0` and `[REDACTED_SECRET:unix_home_path]/Projects/continuum` — e.g., our Erdős odd-girth solve, matmul flip-graph / Strassen-Laderman, Schur-Plücker / Kähler-Schur, LiftedConeDefect, 4D al-Ṭūsī simplex, Clebsch `1/32` cut, `incentre-lattices` Gram matrices — cite exact `file:line`!).
- Save two valid `alg_sieve_v1` JSON catalogs:
  1. `CATALOG_1337_VS_OUR_MATH.json` (Group A = `1337` new solves; Group B = our `36` modern + new `math0`/`continuum` objects)
  2. `CATALOG_1337_VS_HISTORICAL.json` (Group A = `1337` new solves; Group B = our `14` historical Bayt al-Ḥikma / classical objects)
- Run **`aletheia alg-sieve --perms 100000 --seed 42`** on BOTH catalogs, saving:
  - `SIEVE_1337_VS_OUR_MATH.json`
  - `SIEVE_1337_VS_HISTORICAL.json`
- Verify determinism (re-run 1 quick check or confirm byte-identical SHA-256) and inspect ALL Holm-significant hits (`p_holm_strat < 0.05` and `p_holm_pooled < 0.05`), exact class `A_affine_equivalent_over_Q`, `B_one_step_lift`, `C_spectrum_or_fd`, and any cusp/degenerate demotions!

### Step 4: Honest Tool Field-Test Audit + Tier-4 Roadmap
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/ALG_SIEVE_FIELD_TEST_REPORT.md` covering:
1. **What `aletheia alg-sieve` CAUGHT (Verified Hits):** Every statistically significant (`p_holm_strat < 0.05` or `p_holm_pooled < 0.05`) match between `1337`'s new solves and (a) our modern/`math0`/`continuum` catalog and (b) our historical Bayt al-Ḥikma catalog — with exact scores, invariant classes, `p_holm_strat`, `p_holm_pooled`, and mathematical interpretation (separating genuine structural convergence from trivial low-degree coincidences!).
2. **What Tier-3 Guards Correctly REJECTED (Noise & Cusp Control):** How many false cusp/degenerate or random matches were demoted cleanly (`p_holm = 1.0`).
3. **What `aletheia alg-sieve` v1 MISSED or BROKE ON (Honest Stress-Test Diagnosis):**
   - Which of the 28 `1337` solves could not be represented (e.g., asymptotic exponents / rational thresholds like `5 + 10^{-8}` in Erdős `#616`, non-symmetric/directed matrices, multivariate/bivariate polynomials, hypergraph/Ramsey incidence tensors, divisor/modular congruence families, integer overflow near `__int128` limits, or schema friction)?
   - Any runtime bugs, CLI UX friction, or edge cases hit during the live run!
4. **Concrete Tier-4 Upgrade Spec for `aletheia alg-sieve`:** Ranked top 4 exact-integer C11 upgrades (with clear mathematical rationale and effort estimate) directly motivated by this live Erdős/conjecture field test.

### Step 5: Cleanup & Receipt
- Remove temporary worktree `wt_aletheia_fieldtest` cleanly (`git worktree remove`) so zero stray worktrees remain.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/RECEIPT_STAGE2A_SIEVE.md` (**STRICTLY `<= 25` lines!**):
  - `aletheia alg-sieve --self-test` verdict
  - Exact counts: `1337` objects extracted (out of 28 solves, plus how many unrepresentable), our math objects, historical objects, total pairs tested at `B=100,000`
  - Top Holm-significant hits (`1337 vs ours` and `1337 vs historical`, exact `score`, `class`, `p_holm_strat`)
  - Top 3 tool blindspots / Tier-4 upgrades discovered
  - SHA-256 of `ALG_SIEVE_FIELD_TEST_REPORT.md`, `SIEVE_1337_VS_OUR_MATH.json`, `SIEVE_1337_VS_HISTORICAL.json`.
