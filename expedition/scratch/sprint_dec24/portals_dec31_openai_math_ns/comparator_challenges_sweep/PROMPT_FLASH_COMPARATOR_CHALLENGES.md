# Mission: Complete Excavation of `openai/math` Dec 31 `lean/ComparatorChallenges/` & `CONTENTS.md` / `overview.tex`
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/comparator_challenges_sweep`
DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Raw Sources
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/sparse_repo/lean/ComparatorChallenges/` (ALL `.lean` and `.json` files!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/sparse_repo/CONTENTS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/sparse_repo/overview.tex`

## Required Deliverables (in CWD, PR-ready & spotless)
1. **`COMPARATOR_CHALLENGES_OPERATOR_ATLAS.md`**:
   - Inventory ALL challenges in `lean/ComparatorChallenges/` (exact count, Lean declaration names, JSON metadata, statement structure, axiom/sorry/definition hygiene check!).
   - Strip domain labels (`Stage A -> B`) to bare mathematical operators and cluster them by structural mechanism (sphere/ball packing & minimax LP, spectral/graph thin trees & discrepancy, quantum amplitude damping & contractive channels, cosmic censorship / PDE blowup, arithmetic hierarchy / computability, algebraic independence / Diophantine / L-functions, extremal combinatorics / Ryser / Littlewood).
   - Map exact, non-smuggled convergences (`HIGH_EXACT_OPERATOR_MATCH`, `PARTIAL_SHADOW`, `NO_FORCED_LINK`) onto our existing research pillars:
     - `Foundation-0/qlp-bounds` & `Foundation-0/incentre-lattices` (e.g. `BallPacking`, kissing/covering/SDP bounds)
     - `Foundation-0/math0` & `[REDACTED_SECRET:private_org_ref]` (e.g. `ArithmeticHierarchy`, `AbelianVarietyLFunctionNonvanishing`, `AsymptoticallyMinimalLittlewood`, `BalancedRyser`)
     - `Foundation-0/physics0` & `Foundation-0/continuum` (e.g. `AmplitudeDamping`, `AntiDeSitterCosmicCensorship`, `ArnoldCounterexample`)
     - `Moissanite-Labs/kernels` & `siliconcordat/weft-loom` (e.g. `AlgorithmicThinTrees`, `BalancedBoxRouting`, `AmplitudeDamping`)
   - Identify any statement-hygiene subtleties (quantifier order, vacuity risks, non-standard definitions) and rank the **Top 8 Highest-EV Post-Reset Prover Targets**!
2. **`verify_comparator_challenges_shadows.py`**: Pure stdlib exact `int`/`Fraction` script (zero bare `assert`s, zero floats in exact claims, `PYCACHE=0`) running:
   - Automated static hygiene parse across ALL `.lean` & `.json` files in `ComparatorChallenges/` (verifying zero `sorry`/`admit`/custom `axiom`s and reporting exact counts).
   - Exact finite-dimensional `int`/`Fraction` shadow verifiers + matched nulls for AT LEAST 5 distinct challenges (e.g. `BalancedRyser` / `AlgorithmicThinTrees` / `AmplitudeDamping` Kraus contraction / `BallPacking` rational lattice kissing/density / `AsymptoticallyMinimalLittlewood` exact polynomial norms!).
3. Run 3-mode byte-identical parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`), write `SHA256SUMS.txt` (`sha256sum -c` PASS) and `COMPARATOR_CHALLENGES_RECEIPT.md` (`<= 25L`).
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths (retain `openai/math` only as upstream provenance).
