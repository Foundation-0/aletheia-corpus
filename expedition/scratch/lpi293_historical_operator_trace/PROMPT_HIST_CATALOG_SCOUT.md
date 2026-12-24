# LPI-293 Phase 1: Historical Exact-Operator Catalog Across bayt-al-hikma, hist0ria, dead-branch-operators & heritage text

Build a structured, domain-stripped machine-readable catalog of EVERY classical mathematical/scientific operator, proof certificate, and "dead branch" already present across:
1. `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma`
2. `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria`
3. `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-dead-branch-operators`
4. `[REDACTED_SECRET:unix_home_path]/Projects/bayt-zij-b50`
5. `[REDACTED_SECRET:unix_home_path]/hf-datasets/islamic-scientific-heritage-text` (inspect metadata/index/README/top files — do NOT read huge raw dumps into stdout!)

## Exact Task (Budget 180s)
1. Enumerate the studies, Lean files, Python verifiers, and reports across those 4 repos + dataset index.
2. For EVERY distinct historical scholar + operator/construction found (target 25-60 distinct canonical operators!), extract a JSON entry into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/HISTORICAL_OPERATOR_CATALOG.json`:
   ```json
   {
     "id": "tusi_cubic_margin",
     "scholar": "Sharaf al-Din al-Tusi",
     "century_ce": 12,
     "source_repo": "bayt-al-hikma",
     "source_file": "relative/path",
     "bare_formula": "4a^3/27 - x^2(a-x) = (x-2a/3)^2(x+a/3) >= 0",
     "degree": 3,
     "arity_dim": 1,
     "features": ["sos_margin", "cubic_extremum", "positivity_cone", "perturbation_derivative", "exact_rational"],
     "symmetry_group": "none",
     "modern_equivalent_class": "trace_one_gram_axial_envelope",
     "unopened_higher_branch": "quartic_or_rank4_gram_sos_margin_and_matrix_noncommutative_lift",
     "lean_or_r4_verified": true
   }
   ```
   Use a clean, consistent controlled vocabulary of ~24 structural feature tags (for exact bitmask encoding in our upcoming C pattern matcher!):
   `sos_margin`, `discriminant_cusp`, `positivity_cone`, `cubic_extremum`, `quartic_obstruction`, `conic_intersection`, `sym_skew_split`, `phase_cancellation`, `walsh_hadamard_character`, `finite_difference`, `power_sum_bernoulli`, `fixed_point_contraction`, `formal_power_series`, `continued_fraction_rational_approx`, `variational_caustic`, `refraction_extremal_path`, `modular_congruence_sieve`, `elliptic_congruent_curve`, `binomial_pascal_recurrence`, `geodesic_projection`, `matrix_lifting_candidate`, `noncommutative_obstruction`, `sector_conditioning`, `exact_rational`.
3. Also add a second top-level JSON array `"modern_frontier_classes"` with ~15-20 entries encoding our active modern problem classes (`math0` odd-girth / Clebsch `2K_2` / Spectral Turan rank-3 / Union-Closed, `continuum` 3D Gram envelope & rank-4 open frontier, `point-charges` Maxwell caustic `6->4` & `N=5,7,8`, `incentre-lattices` fractal/quadrilateral, `verge` copositivity & fibre pricing, `SiliQuant` `H_a = H + aI` & Hadamard rotation, `NeDO` `SO(3)` Gram, `SGQ4`/`P537`, bare-metal C++ diffusion flow, and generic `F_p` finite-difference lifting — ZERO mention of private repo names!) using the EXACT SAME 24 feature tags!
4. Write a concise summary `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_HIST_CATALOG.md` (STRICTLY <= 20 lines) reporting:
   - Total historical operators cataloged (by repo + century span)
   - Total modern frontier classes cataloged
   - Top 5 most striking dead-branch / unopened-door candidates already visible in `hist0ria-dead-branch-operators` & `bayt-al-hikma`
   - SHA-256 of `HISTORICAL_OPERATOR_CATALOG.json`
   - Confirm valid JSON (`python3 -I -B -m json.tool`) and zero `__pycache__`.
