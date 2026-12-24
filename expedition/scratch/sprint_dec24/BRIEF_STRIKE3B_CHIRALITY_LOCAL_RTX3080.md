# Brief: Strike 3b Rapid Follow-Up — Exact `O(4)\SO(4)` Chirality Wall Test + Hard Monotone Equilibrium (Local RTX 3080, <=10 min)

**Engine:** `codex / gpt-6.3-astra` (Zero Claude — H4 compliant)
**Compute:** Local RTX 3080 Laptop (currently idle, `2 MiB`). **MANDATORY K-06 Guard:** Wrap EVERY GPU script with:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
**Output Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/`
**Hard Budget:** Finish total wall time in `<= 10 minutes` (2 compact GPU scripts, `WEIGHTS=0`, release GPU `<50 MiB` on exit).

## 1. Scientific Hypothesis (SOP-25(b) Exact Symmetry Audit of Strike 3b's `0.75%` Collapse!)
In Strike 3 (`scratch/sprint_dec24/strike3_orthogonal_primitives/learned.py`), learned `SO(4)` parallel scan scored `0.75%` on `S_5` word composition (even at `L=32` in-distribution: `~0.9%` = literal `1/120` chance!).
**Exact Algebraic Hypothesis:** Every irreducible representation of `S_5` of dimension `<= 4` is either 1-dimensional (`1` or `sgn`, which kills `A_5` and collapses `S_5 -> Z_2`) or one of the two 4-dimensional irreps (`std`, `std ⊗ sgn`), BOTH of which map transpositions to matrices of determinant `-1` (inside `O(4) \ SO(4)`!). Twisting a 4D irrep by `sgn` multiplies its determinant by `(-1)^4 = +1`, leaving `det = -1` invariant. Therefore:
- **`S_5` has ZERO faithful homomorphisms into `SO(4)` (or any direct sum of `SO(4)` blocks: every block image is either `<= Z_2` or fails `det = +1`!)**
- **HOWEVER:**
  1. **`A_5` (60 elements, simple, non-abelian, `det = +1`) DOES embed faithfully into `SO(3) subset SO(4)`!**
  2. **`S_5` (120 elements, `det = +-1`) DOES embed faithfully into `O(4)`** (simply adding 1 reflection / parity bit `s in {+1, -1}` or Householder reflection `H = I - 2 u u^T`!) **AND into `SO(5)`** (via `std ⊕ sgn`, which has `det = (-1)*(-1) = +1`!)!

## 2. Part 1 — Exact `Q` / Group-Theoretic Proof Script (Zero Floats, CPU)
Write `verify_chirality_obstruction.py` (exact stdlib `int`/`Fraction`, 0 floats, 0 bare `assert`s, 3-mode R4 parity):
1. Construct exact multiplication tables of `S_5` (120 elements) and `A_5` (60 elements).
2. Construct explicit exact rational faithful embeddings:
   - `A_5 -> SO(4)` (over `Q` or explicit exact `Q(sqrt(5))` / exact orthogonality check — or exact rational `SO(5)` via even permutation matrices, and verify `A_5` 3D icosahedral / 4D standard irrep has `det = +1` on ALL 60 elements of `A_5`!).
   - `S_5 -> O(4)` via standard 4D permutation-orthogonal representation (exact `Fraction` matrices in the Gram-Schmidt orthogonal complement of `(1,1,1,1,1)` or exact integer representation on `Z^4` with invariant bilinear form): verify `det(tau) = -1` on all 60 odd permutations, `det = +1` on all 60 even permutations, and `120/120` distinct matrices.
   - `S_5 -> SO(5)` via `std ⊕ sgn` (exact `5x5` signed permutation matrices!): verify `det(g) = +1` on ALL `120/120` elements of `S_5`, `M^T M = I_5`, and `120/120` distinct!
3. Prove programmatically from the character/normal-subgroup structure of `S_5` (normal subgroups are `{1}, A_5, S_5` only) + irrep degrees `(1, 1, 4, 4, 5, 5, 6)` that EVERY homomorphism `S_5 -> SO(4)` has `A_5 subset ker(phi)` (hence image size `<= 2`, abelian)!
4. Include `>= 4` planted faults caught.

## 3. Part 2 — Controlled 2×3 Factorial GPU Experiment on Local RTX 3080 (Read `learned.py` First!)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/learned.py` to keep the baseline architecture comparable AND check whether `400` updates or layer architecture itself was also a bottleneck!
Run a clean, fast, preregistered **2×3 + oracle-init factorial probe** (3 seeds `17, 29, 43`, `L_train = 16` or `32`, evaluate `L_eval = L_train` ID AND `4x L_train` OOD!):
- **Groups tested (2):**
  1. **`A_5`** (60 elements — embeds faithfully in `SO(4)`, `O(4)`, `SO(5)`!)
  2. **`S_5`** (120 elements — **OBSTRUCTED in `SO(4)`**, embeds faithfully in `O(4)` and `SO(5)`!)
- **Transition-group parameterizations tested (3, matched param budget & step count — use enough steps so at least one arm learns if learnable, e.g., 1-layer pure scan + multi-layer scan, ~1,000–2,000 updates on small `L=16..32` takes only ~30–60s on RTX 3080!):**
  1. **`SO(4)`** (Cayley / `exp(skew_4)`, `det = +1` locked)
  2. **`O(4)`** (Householder-augmented `SO(4)`: `H(u) @ R` or learned reflection gate `diag(1,1,1,s)` with smooth STE / continuous Householder reflection `I - 2 * alpha * u u^T` where `alpha in [0, 1]`, allowing `det in [-1, +1]` and snapping to `{-1, +1}`!)
  3. **`SO(5)`** (Cayley / `exp(skew_5)`, `det = +1` in 5D — zero discrete reflection gate needed, completely smooth Lie algebra!)
- **CRITICAL DIAGNOSTIC ABLATION (isolates Algebra vs Optimization!):**
  Include a **1-layer single-head pure group-scan probe** (no 4-layer Transformer/MLP confounding!) with token embeddings mapped directly to `SO(4)` / `O(4)` / `SO(5)` transition matrices, prefix-scanned left-to-right, and read out by a linear classifier on the flattened final matrix!
  - If **1-layer `SO(5)` / `O(4)` learns `S_5` to `>95%` (ID AND `4x` OOD!)** while **1-layer `SO(4)` collapses on `S_5` yet solves `A_5` to `>95%`**: **100% AIRTIGHT CAUSAL PROOF OF THE `O(4)\SO(4)` CHIRALITY WALL!**
  - If even 1-layer `SO(4)` fails `A_5` or `SO(5)` fails `S_5`: diagnose exact optimization bottleneck (e.g., compare Cayley gradient norm, initialization scale, and oracle-initialized fine-tuning!).
- Log exact wall time, NVML power/energy, peak VRAM, and GPU release (`<50 MiB`).

## 4. Part 3 — Bonus Hard-Instance Monotone Equilibrium Check (<= 2 minutes on Local RTX 3080)
In Strike 3 Experiment C (`equilibrium.py`), `K=16/32/64` all hit `100%` on 12–24 var signed-path 2-SAT (ceiling saturation).
Run a 2-minute harder-instance sweep (e.g., longer signed paths `N=64, 128` OR harder random/cyclic 2-SAT with `alpha = 0.01..0.05`) to test whether:
1. Monotone equilibrium shows **strict accuracy improvement `K=8 < K=16 < K=32 < K=64`** on longer paths before saturating, AND
2. What happens on **general non-path / cyclic 2-SAT** (honest scope boundary check!), AND
3. Check if `ncu` / `nsys` or PyTorch profiler is available locally on RTX 3080 (report honestly if restricted/unavailable; do NOT bypass any permission check!).

## 5. Deliverables
Write all code/JSONs/SHA256SUMS cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/`, with `WEIGHTS=0` and GPU released (`<50 MiB`), and write a crisp `<=40L` summary receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/SUMMARY_STRIKE3B_CHIRALITY.md`
(clear PASS/FAIL verdicts on every factorial cell, exact numbers across all 3 seeds, and crisp scientific conclusion).
