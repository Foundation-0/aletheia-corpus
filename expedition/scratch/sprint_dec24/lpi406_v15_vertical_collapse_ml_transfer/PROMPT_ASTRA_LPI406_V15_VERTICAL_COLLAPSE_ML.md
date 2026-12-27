# Stage-2 ML & Weight-Space Compression Transfer Study: Zero-Lateral-Drift Vertical Pruning & Quantization, Prestress Sign-Reversal Stability, and Buckling/Cusp Snap-Through Cliffs

## Mission & Read-Only Stage-1 Pure-Math Source
Read the verified Stage-1 pure-mathematics deliverable (READ-ONLY — do NOT modify any file inside it!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/lean/` (543 `Init`-only Lean 4.37.1 theorems across 22 modules: Maxwell-Calladine, Bolker-Roth `K(3,3)` conic singularity, Connelly prestress stability vs sign-reversal destabilization, discrete Euler buckling, cusp potential `4 a^3 > 27 b^2`, and zero-lateral-drift vertical collapse + its 4 falsified textbook phrasings!)

Now design, preregister (SHA-256 BEFORE running sweeps!), formalize (`Init`-only Lean 4.37.1, reusing relevant core lemmas cleanly plus new Stage-2 transfer theorems in `Transfer.lean`), execute, and honestly test the **Stage-2 ML & Model-Compression Transfer** of those exact structural-rigidity and controlled-collapse laws to neural network pruning, weight smoothing/quantization, factorized parameter redundancy, and sign-reversal / snap-through instabilities.

Be strictly adversarial and honest: test BOTH where Stage-1's structural laws genuinely transfer (mirror-paired / counter-cut vertical collapse preventing lateral subspace drift, rigidity-rank auditing catching hidden flexes missed by naive parameter counts, prestress sign-reversal flipping second-order stability, and cusp snap-through cliffs under progressive compression), AND where standard ML remedies or Stage-1's own documented failure modes beat or limit the naive transfer (Hessian/ridge OBS compensation vs mirror cuts, `symmetric_spread` preserving mean while widening variance `2 -> 4`, non-level layer scales inducing drift despite matched balances, and strong `L2` weight decay / normalization pushing `a <= 0` to eliminate double-well snap-through!). Never spin a negative, reversal, or tie into a win.

## Three Exact Transfer Pillars (16 Paired Seeds, SHA-256 Preregistered Primary Holm Family)

### Pillar 1 — Zero-Lateral-Drift Vertical Pruning & Quantization Smoothing (`Collapse.lean` + `Toppling.lean`)
- Transfer Stage-1's `zero_drift_iff` (level-base horizontal balance + vertical moment balance), `symmetric_cuts`, `asymmetric_cut_moment` (`>= M(g - a)d`), `mirror_cut_least` (full mirror counter-cut minimal), AND Stage-1's own two falsified phrasings (`symmetric_spread` widening footprint `2 -> 4` unless loaded members are vertical; `level_base_needed` requiring matched scale/height!) to **structured channel pruning and activation-smoothing quantization of multi-layer linear / residual blocks**:
  - Task: reduce active channel budget / weight bit-width along a controlled compression axis while protecting task-relevant output directions (zero lateral drift onto orthogonal/held-out task subspaces!).
  - Compare 4 matched compression rules across 16 paired seeds under identical sparsity / bit budgets:
    1. Greedy asymmetric magnitude pruning / asymmetric outlier clipping (tests whether asymmetric cuts trigger lateral representation tilt / off-axis drift!),
    2. **Mirror-paired / counter-cut vertical-collapse pruning & smoothing** (derived from `symmetric_cuts` & `mirror_cut_least`: enforcing exact first-order lateral balance and moment balance across paired opposite-signed/mirror channels),
    3. Classical second-order Hessian / ridge OBS-style weight compensation (testing honestly whether classical Hessian compensation matches or beats mirror cuts on task loss and lateral drift!),
    4. **Adversarial Stress Arms (Testing Stage-1's Own Counterexamples!):**
       - *Spread Stress (`symmetric_spread`):* slanted/correlated channels where mirror-paired pruning keeps the mean output centered (`0` first-order lateral drift) yet *increases output variance / spectral spread* compared to vertical/orthogonalized whitening!
       - *Non-Level-Base Stress (`level_base_needed`):* heterogeneous layer-norm / per-channel scale mismatch where balancing raw weights without equalizing scales still produces nonzero lateral output rotation!

### Pillar 2 — Rigidity-Rank Auditing vs Parameter-Count Heuristics in Bilinear / Low-Rank Factorizations (`Rigidity.lean` + `Conic.lean`)
- Transfer Stage-1's Maxwell-Calladine index (`m - s = d V - E - d(d+1)/2`, double banana having zero count yet `m = 1, s = 1`) and Bolker-Roth `K(3,3)` conic singularity (general position `(0, 0)` vs conic alignment `(1, 1)`) to **rank-constrained / factorized weight layers ($W = U V^\top$ / bilinear multi-branch blocks)**:
  - Compare: (a) naive parameter-count / dimension-count compressibility predictor, (b) singular-value / Frobenius magnitude predictor, and (c) **exact Jacobian rigidity-matrix rank & self-stress auditor** (distinguishing true rigid constraints from coincident geometric degeneracies that create paired flat zero-curvature flexes and redundant gradient cancellations!).
  - Test across 16 paired seeds on generic vs near-singular/conic-aligned factorizations: verify whether the rigidity-rank auditor detects hidden flat directions (`m > 0`) and gradient redundancies (`s > 0`) missed by naive parameter counting, AND test honestly where small random noise / isotropic weight decay lifts the exact conic degeneracy so generic parameter counting already succeeds!

### Pillar 3 — Prestress Sign-Reversal Collapse (`Prestress.lean:178,191`) & Cusp / Buckling Compression Cliffs (`Column.lean` + `Cusp.lean`)
- **Part 3A (Prestress Sign-Reversal Under Quantization / Weight-Sign Flips):**
  - Transfer Stage-1's exact prestress stability (`(2, 2, -1)` stabilizing second-order motions) vs sign-reversal destabilization (`(-2, -2, 1)` flipping the exact quadratic form `Q(-w) = -Q(w)`!) to **flat-valley / skip-coupled residual blocks under low-bit quantization or sign perturbations**:
  - Test across 16 paired seeds whether a single sign flip on a prestressed coupling edge transforms a second-order-stable flat mode into exponential instability (matching Stage-1's exact sign-reversal law!), and compare sign-preserving quantization vs unconstrained nearest-grid rounding!
- **Part 3B (Euler Buckling & Cusp Snap-Through Cliff `4 a^3 > 27 b^2` Under Progressive Compression):**
  - Transfer Stage-1's discrete Euler buckling critical load `P_c` (`k = 3, L = 2`: load `3` for 2 links, `3/2` for 3 links) and cusp bifurcation (`4 a^3 > 27 b^2`, fold energy release `27 r^4 / 4`, discontinuous jump `> 3 r`, PLUS `a = 3, b = 4` non-monotone single equilibrium!) to **progressive bit-width / sparsity compression of coupled nonlinear layers**:
  - Test whether crossing the exact buckling / fold-bifurcation boundary causes discontinuous accuracy/state snap-through (`> 3 r`) rather than smooth linear error accumulation, AND test honestly whether adding sufficient positive curvature / weight decay (`a <= 0`) eliminates the double well and turns snap-through into smooth monotone degradation!

## Strict Engineering, Verification & Hygiene Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/deliverable/`
2. **Environment Constraints:**
   - Export on every shell command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
   - NEVER run `pkill`, `killall`, or `leanchecker --help`.
   - Use pure Python standard library (`fractions.Fraction`, `math`, `csv`, `json`, `hashlib`, etc.) for all scripts so 3-mode parity runs cleanly on system `python3`.
3. **Preregistration & Statistical Discipline:**
   - Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running sweeps, specifying the 16 paired seeds, exact primary two-sided sign-test family with Holm-Bonferroni correction at $\alpha = 0.05$, exact matched budgets, and explicit falsification/kill gates.
   - Save raw per-seed CSVs (`pairs.csv`, `primary.csv`, plus pillar CSVs), `study.py`, `replay.py`, `verify_exact_oracle.py`, `check_modes.py`, `mode_checks.json`, and `oracle_replay.txt`.
   - ZERO bare `assert` statements (`ast.Assert` count = `0` across every `.py` file!).
   - Verify all 3 strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exit `0`, produce `0` bytes stderr, and reproduce every CSV byte-identically across modes!
4. **Formal Verification (`Init`-only Lean 4.37.1, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml` (or `lakefile.lean`), `lake-manifest.json`, minimal core modules reused from Stage 1 (only what `Transfer.lean` imports so build is fast!), new `Transfer.lean` proving the Stage-2 compression/pruning/sign-flip/cusp transfer & stress-arm theorems, `Check.lean`, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build --wfail`, `leanchecker --fresh` (NEVER `--help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`!
5. **External Prose & Hygiene (`apros` Gate — Mandatory):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before writing `deliverable/FINDINGS.md` (`<= 30` lines), `deliverable/README.md`, and `deliverable/VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md`.
   - Every single numerical figure in `FINDINGS.md` and `VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md` MUST match the exact fractions/percentages in the raw CSVs and oracle output (zero imprecise shorthand or mismatched denominators!).
   - Zero internal tracking IDs (`V1`..`V20` word-boundary, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names, zero `.html` files, honest `N0`/`N1` attribution (zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files and fix until `0 failures, 0 warnings`.
6. **Seal `SHA256SUMS`:**
   - Remove all `.lake/`, `__pycache__/`, and `.pyc` files from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` (sorted relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 100% OK.
   - Confirm Stage-1 source deliverable checksums remain untouched.
