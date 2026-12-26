# Deterministic C Exact-Operator Historical Trace & Unopened-Doors Prover

Build a **deterministic, zero-warning C11 exact-operator pattern-matching and branch-lifting engine** over our catalog of 59 historical mathematical/scientific operators and 13 pure-mathematics frontier classes, calibrate every cross-class bridge against an exact degree-preserving permutation null in C, and then **open and prove (or certify exact obstructions for) the top 5 ranked Unopened Historical Doors** in exact rational arithmetic (`fractions.Fraction`).

## Input
- Catalog JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json`
- Working / output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/`
- Note: Do NOT hardcode results only for this one file. Design the C engine so `./hist_op_matcher <any_catalog.json>` works cleanly on ANY JSON adhering to the same schema (`feature_vocabulary`, `historical_operators`, `modern_frontier_classes`).

## Strict Engineering & Mathematical Discipline
- **Determinism first:** Every hash, sort tie-breaker (sort by score desc, then exact integer numerator/denominator, then lexicographic `id`), PRNG draw (`splitmix64` with fixed explicit seed), and output formatting MUST be 100% deterministic across runs and compiler optimization levels (`-O3` vs `-O0 -fsanitize=address,undefined`).
- **Exact-operator discipline (zero forced analogies):** A historical-to-modern bridge or unopened door only counts as **OPENED** if you prove a genuine exact algebraic identity, inequality, resolvent, congruence, or cone certificate over $\mathbb{Q}$ or $\mathbb{F}_p$. If a top-ranked door fails exact lifting or hits a genuine structural wall, prove and report the exact obstruction (`OBSTRUCTED` / `REJECTED`) honestly.
- **Public-ready hygiene:** ZERO em dashes or en dashes (`—`, `–`), ZERO `/home/` paths in code comments or markdown reports, ZERO internal tracking IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`), ZERO `__pycache__`, ZERO bare `assert` statements in Python.

## Deliverable 1: Compiled C11 Pattern-Matching & Branch-Out Engine (`hist_op_matcher.c`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/hist_op_matcher.c` (pure ISO C11 + libc/libm, zero external dependencies):
1. **Strict self-contained JSON parser** reading `feature_vocabulary`, `historical_operators` (`id`, `scholar`, `century_ce`, `source_repo`, `degree`, `arity_dim`, `features`, `symmetry_group`, `lean_or_r4_verified`, `unopened_higher_branch`), and `modern_frontier_classes` (`id`, `degree`, `arity_dim`, `features`, `symmetry_group`).
2. **Canonical 64-bit Algebraic Fingerprint & Typed Lift-Transition Engine:**
   - Bitmask each operator's 24-feature subset into `uint64_t mask`.
   - Define 8 explicit **typed algebraic lift transitions** (bitmask `uint8_t lift_mask`):
     - `L1_DEGREE_LIFT` (degree $d \to d+1$ or higher, e.g. cubic $\to$ quartic / rank-3 $\to$ rank-4)
     - `L2_SCALAR_TO_CONE` (scalar extremum/inequality $\to$ PSD/copositive/Gram cone)
     - `L3_REAL_TO_MOD_FP` (Archimedean/real identity $\to$ finite-field $\mathbb{F}_p$ / modular sieve)
     - `L4_UNCONDITIONED_TO_SECTOR` (global moment $\to$ sector/support-conditioned lift)
     - `L5_COMMUTATIVE_TO_NONCOMM` (commutative/ultrametric $\to$ noncommutative/matrix obstruction)
     - `L6_CONIC_TO_CAUSTIC_GALOIS` (conic/discriminant cusp $\to$ quartic/Galois caustic stratification)
     - `L7_SINGLE_TO_HARMONIC_WALSH` (phase cancellation / symmetry split $\to$ Walsh-Hadamard / character spectrum)
     - `L8_FINITE_SUM_TO_SERIES` (finite difference / power sum / recurrence $\to$ formal series / resolvent)
   - Implement FOUR deterministic analyses in C:
     - **(A) Chronological Lineage DAG:** Directed historical edges $(u \to v)$ with `century_u <= century_v` (`id_u != id_v`), overlap $|A \cap B| \ge 2$, and non-empty lift delta; find the longest multi-century exact-operator chains!
     - **(B) Cross-Class Pattern Matching + Exact Missing-Lift-Gap Vector:** Score every `(historical_op, modern_class)` pair using exact popcount $|A \cap B|$, asymmetric containment $|A \cap B|/|A|$, Jaccard, exact IDF-weighted rare-primitive overlap (computed cleanly from the corpus feature frequencies), AND compute the exact missing-feature bitmask `B & ~A` and missing-lift transitions!
     - **(C) Exact Permutation Null Calibration (`B = 10000`, fixed seed `0xA1E7E1A293ULL`):** Generate $B = 10{,}000$ degree-preserving null shuffles of the bipartite feature incidence matrix (preserving each operator's feature count via exact swaps or Fisher-Yates draws per degree strata), compute exact empirical $p = (\text{hits} + 1) / (B + 1)$ AND Holm-Bonferroni adjusted $p_{\mathrm{Holm}}$ for every candidate bridge!
     - **(D) Three Structural Discovery Rankings:**
       1. **Top 15 Unopened Historical Doors ("1-to-2-Lift-Away Missed Forks"):** Historical operators sharing $\ge 3$ exact primitives with a modern frontier class (significant under $p_{\mathrm{Holm}}$) separated by a sharp, typed missing-lift delta.
       2. **Top 10 Historical Convergence Hubs:** Classical operators whose algebraic mask simultaneously anchors $\ge 3$ distinct modern frontier classes.
       3. **Top 10 Orphaned Dead Branches:** High-IDF classical operators with strong structural complexity (`popcount >= 3`) whose best modern-class overlap is low — signaling neglected classical machinery not yet connected to our modern classes!
3. **Compilation & Determinism Verification:**
   - Compile BOTH:
     - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_op_matcher hist_op_matcher.c -lm`
     - `gcc -std=c11 -O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined -o hist_op_matcher_san hist_op_matcher.c -lm`
   - Support CLI flags: `./hist_op_matcher <catalog.json> [--json-out <out.json>] [--null-iters 10000] [--self-test]`
   - Run `--self-test` (internal unit tests on bitmasks, IDF symmetry, null reproducibility, tie-breaking, negative synthetic orthogonal controls).
   - Run `./hist_op_matcher HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json --json-out MATCHER_RESULTS_PURE_MATH.json` TWICE with `-O3` AND ONCE with `./hist_op_matcher_san` (`-O0 + ASan/UBSan`); verify **exact byte-for-byte identical SHA-256** of both stdout AND `MATCHER_RESULTS_PURE_MATH.json`!

## Deliverable 2: Exact-Q R4 Verifier of Top 5 Unopened Doors (`verify_unopened_doors_pure_math.py`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/verify_unopened_doors_pure_math.py` (stdlib only: `fractions.Fraction`, `math`, `itertools`, `json`, `hashlib`; zero bare `assert`s; explicit `check()` harness):
1. Read `MATCHER_RESULTS_PURE_MATH.json` and select the **Top 5 distinct Unopened Historical Doors / Missed Forks** ranked by the C engine (covering at least 4 distinct scholars and at least 3 distinct lift transitions!).
2. For **EACH** of the 5 doors, construct and run an **exact-$\mathbb{Q}$ (or exact-$\mathbb{F}_p$) theorem/obstruction test**:
   - Prove a genuine, non-trivial lifted algebraic identity, sharp envelope bound, resolvent/Galois stratification, finite-difference congruence, or exact counterexample/obstruction!
   - Include at least **2 adversarial tamper checks per door** (total `>= 10` tampers across distinct failure modes that MUST trigger explicit `TAMPER_REJECTED` failures when perturbed!).
   - Assign an honest verdict per door: `OPENED_EXACT_THEOREM`, `PARTIAL_WITH_EXACT_OBSTRUCTION`, or `OBSTRUCTED_REJECTED`.
3. Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm rc=0, empty stderr, **bit-identical stdout SHA-256 across all 3 modes**, zero `__pycache__`.

## Deliverable 3: Report & Receipt
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/OPUS56_HIST_TRACE_REPORT.md`:
   - Executive synthesis of the compiled C engine, determinism proof (`-O3` vs `-O0+ASan/UBSan` SHA-256 parity), permutation null statistics ($B = 10{,}000$, Holm-Bonferroni), longest chronological lineage chains, Convergence Hubs, Orphaned Dead Branches, and exact algebraic derivations + verdicts for all 5 tested Unopened Historical Doors.
2. Run hygiene check on `hist_op_matcher.c`, `verify_unopened_doors_pure_math.py`, and `OPUS56_HIST_TRACE_REPORT.md` (locate `audit_hygiene.py` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` or `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/`; ensure `ok=True`, zero findings, zero em/en dashes, zero `/home/` paths, zero internal IDs).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_OPUS56_HIST_TRACE.md` (**STRICTLY <= 22 lines**) with:
   - Exact C compilation status (`-O3` & `-O0+ASan/UBSan`, 0 warnings, 0 sanitizer errors)
   - Bit-identical SHA-256 of C matcher stdout & `MATCHER_RESULTS_PURE_MATH.json` across `-O3` and `-O0+ASan/UBSan`
   - Permutation null summary (`B=10000`, count of Holm-significant bridges, top convergence hub, top orphaned dead branch)
   - 5 tested Unopened Historical Doors (1 line each: scholar/op -> lift -> exact theorem/obstruction + verdict)
   - 3-mode R4 stdout SHA-256 + check/tamper counts + hygiene `ok=True` + SHA-256 of all 3 deliverables.
