# Ready patches

Base: `7dea51c0`; all three patches pass `git apply --check` on main.

1. `refactor/c15-small-polynomial-mass` — `d7e3f19866bc14d161c381e47634ce99a542a998`
   - Patch: `ready_prs/01_issue1_small_polynomial.patch`
   - `lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial`: RC=0, 5.024 s, zero warnings.
   - `lake build OAI.NumberTheory.BSD.RADCOM.C15.BinaryForm`: RC=0, 5.308 s, zero warnings.
   - `exists_many`: `[propext, Classical.choice, Quot.sound]`; 1 public theorem, 1 rewritten private lemma.
2. `refactor/tensor-rate-triangle-behrend` — `c8ab322e3256b223c9e19b4d06bfd4e94e90649d`
   - Patch: `ready_prs/02_issue2_triangle_behrend.patch`
   - `lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle`: RC=0, 20.738 s, zero warnings.
   - `Triple.tri`: `[propext, Classical.choice, Quot.sound]`; 2 existing lemmas (`pull`, `tri`), 1 new private lemma.
3. `feat/bsd-algebraic-leading-term-and-sym2-bridges` — `9dfbb5ca4059968fb470dc52713482f3ccccf841`
   - Patch: `ready_prs/03_unique_bsd_algebraic_bridges.patch`
   - `lake build OAI.NumberTheory.BSD.LeadingTerm.SensorSeparation`: RC=0, 3.002 s, zero warnings; 2 theorems.
   - `lake build OAI.NumberTheory.BSD.LeadingTerm.HeightIndex`: RC=0, 2.354 s, zero warnings; 2 theorems.
   - `lake build OAI.NumberTheory.BSD.AtlasEuler.SymSquareDefect`: RC=0, 2.600 s, zero warnings; 4 theorems.
   - `coefficient_scale`, `logDerivative_scale`, `polarization_det`, `determinant_basis_change`, `trace_bounds`, `trace_bounds_of_lt`, `euler_factor_split`: `[propext, Classical.choice, Quot.sound]` each.
   - `defect_identity`: `[propext]`. All 8 exported theorems checked; no other axioms.

Each branch has zero file overlap with `origin/main...origin/shared-costs`; patch leak scan: `RG_EXIT=1`.
All commits have the requested author and committer. No push or PR was made.
Checkout is back on `main`; tracked files are clean. The pre-existing untracked `lake-manifest.json` was preserved.
