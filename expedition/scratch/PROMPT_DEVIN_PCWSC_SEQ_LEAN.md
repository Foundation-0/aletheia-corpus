# Task: Pure-Init Lean 4.36.0 Depth-L Telescopic Certificate Library (`EXP-PC-WSC-SEQ`)

You are writing the formal Lean 4.36.0 Pure-Init proof library for `EXP-PC-WSC-SEQ` (Multi-Layer Drift-Absorbing Sequential Weight Compilation) in `$HOME/Projects/expedition/studies/pc-wsc-seq/lean/`.

## Exclusive File Ownership
Write ONLY these two files (do NOT touch any sibling directories or other files):
1. `$HOME/Projects/expedition/studies/pc-wsc-seq/lean/PCWSCSeqDepthCert.lean`
2. `$HOME/Projects/expedition/studies/pc-wsc-seq/lean/VerifyAxioms.lean`

Existing config files already in `lean/`: `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, `lake-manifest.json` (`"packages": []`). Do NOT modify them.

## Hard Lean 4.36.0 Pure-Init & Static-Audit Constraints (FAIL-CLOSED)
1. **Literal `[]` axioms on EVERY public theorem**:
   - Running `#print axioms` on EVERY single theorem in `PCWSCSeqDepthCert` MUST output:
     `'<thm>' does not depend on any axioms`
   - Zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
   - Zero `sorry`, `admit`, `axiom`.
2. **Banned directives & tactics (for strict static Lean audit + literal `[]` axiom purity)**:
   - Do NOT use ANY of: `import Mathlib`, `import Lean`, `omega`, `decide`, `native_decide`, `simp`, `dsimp`, `grind`, `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `macro`, `elab`, `syntax`, `set_option`, `attribute`, `instance`, `export`, `notation`, `variable`, `include`, `private`, `protected`, `noncomputable`, `run_cmd`, `#eval`.
   - Use ONLY constructive `Init` proofs: `rfl`, `rw`, `exact`, `apply`, `intro`, `induction`, `cases`, `match`, `have`, `let`, `refine`, `constructor`, `congrArg`, `Eq.trans`, `Eq.symm`, `Nat.le_trans`, `Nat.add_le_add_left`, `Nat.add_le_add_right`, `Nat.mul_le_mul_left`, `Nat.mul_le_mul_right`, `Nat.zero_le`, `Nat.succ_le_succ`, `Nat.add_comm`, `Nat.add_assoc`, `Nat.mul_comm`, `Nat.mul_assoc`, `Nat.mul_add`, `Nat.add_mul`, `Nat.mul_zero`, `Nat.zero_mul`, `Nat.mul_one`, `Nat.one_mul`, `Nat.add_zero`, `Nat.zero_add`, `Nat.succ_sub_succ_eq_sub`, `Nat.ble`, `Nat.beq`, etc., and constructive `Int` via `Int.ofNat` / `Int.negSucc` or signed-pair `(p, n : Nat)` / explicit `Int` induction or `Int` core lemmas that do NOT use `propext`/`Quot.sound`.
   - IMPORTANT: Check carefully which `Int.*` stdlib lemmas in Lean 4.36.0 use `propext` or `Quot.sound`! Always verify `#print axioms` on EVERY theorem using `lake build` in a temporary directory (so you verify zero axioms!) and delete any temporary `.lake/` before finishing!
   - Prefer clean constructive types (`Nat`, signed difference `SInt` / `RatPair`, `List Nat` / `List Int` vectors, or `Int` with proven axiom-free helpers) so that every algebraic identity (ring laws, inner product, squared norm, Cauchy-Schwarz, orthogonal decomposition, telescoping sums) has literal `[]` axioms!
3. **Theorem Count & Quality**:
   - At least **115 substantive public `theorem`s** (target `115–130` public theorems, `0` `private` theorems).
   - Zero trivial tautologies (`x = x`), zero `True` conclusions, zero vacuous `False -> ...` theorems. Every theorem must state a genuine mathematical/structural property used in the theory of multi-layer sequential weight compilation.
   - Zero compiler warnings (`0` unused variables, `0` deprecated lemmas, `0` linter warnings).
4. **`VerifyAxioms.lean`**:
   - Must `import PCWSCSeqDepthCert` and run `#print axioms PCWSCSeqDepthCert.<thm>` for EVERY SINGLE public theorem in `PCWSCSeqDepthCert.lean` (100% coverage!).

## Required Mathematical Sections in `PCWSCSeqDepthCert.lean`

Organize cleanly under `namespace PCWSCSeqDepthCert`:

### Section 1: Axiom-Free Constructive Arithmetic, Signed Integers (`Z`), & Rational (`QPos` / `QRat`) Algebra (~25 theorems)
- Constructive `Nat` ordering/monotone/ring lemmas (`nat_le_add_both`, `nat_mul_le_mul_both`, `nat_ble_true_le`, `nat_beq_true_eq`, `nat_sq_expand`, `nat_am_gm_sq` `2*a*b <= a*a + b*b`, `nat_double_sq_bound` `(a+b)^2 <= 2*a^2 + 2*b^2`, `nat_pow_mono`, etc.).
- Constructive exact signed integer / vector operations (`Int` or explicit `SInt` with `add`, `neg`, `sub`, `mul`, `sq`, `dot`, `normSq`, `eqv` or `Int` directly if axiom-free!) with exact ring identities:
  - Commutativity, associativity, distributivity, negation, subtraction, `sq_nonneg`, binomial expansion `(a + b)^2 = a^2 + 2ab + b^2`, `(a - b)^2 = a^2 - 2ab + b^2`, parallelogram law `(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)`.
- Exact rational comparison via cross-multiplication `ratLe (n1 d1 n2 d2 : Nat) : Prop := n1 * d2 <= n2 * d1` (for positive denominators) with reflexivity, transitivity (via positive denominator cancellation), monotonicity under addition and multiplication, and scaling invariance.

### Section 2: Exact Vector Inner Product, Orthogonal Projection & Cauchy-Schwarz (~20 theorems)
- Vectors over exact integers (`Vec := List Int` or `List SInt` with exact length-preserving ops `vadd`, `vsub`, `vneg`, `vscale`, `vdot`, `vnormSq`).
- Bilinearity of `vdot` (symmetry, left/right additivity, scaling, negation).
- Exact squared-norm expansion: `vnormSq (vadd a b) = vnormSq a + 2 * vdot a b + vnormSq b` and `vnormSq (vsub a b) = vnormSq a - 2 * vdot a b + vnormSq b`.
- Exact Pythagorean theorem: if `vdot a b = 0`, then `vnormSq (vadd a b) = vnormSq a + vnormSq b` and `vnormSq (vsub a b) = vnormSq a + vnormSq b`.
- Exact Cauchy-Schwarz inequality over integer vectors: `(vdot u v)^2 <= vnormSq u * vnormSq v` (proved constructively by induction on list length via Lagrange's identity / `2ab <= a^2 + b^2`!).
- Exact scaled orthogonal projection (`projNum u v := vdot u v`, `orthResid u v := vsub (vscale (vnormSq u) v) (vscale (vdot u v) u)`):
  - Exact orthogonality: `vdot (orthResid u v) u = 0`!
  - Exact norm reduction: `vnormSq (orthResid u v) + (vdot u v)^2 * vnormSq u = (vnormSq u)^2 * vnormSq v` (so `vnormSq (orthResid u v) <= (vnormSq u)^2 * vnormSq v`).

### Section 3: Telescopic Multi-Layer Depth-L Drift Bound (~25 theorems)
- Define exact multi-layer drift recurrence over `List (Nat × Nat)` (pairs `(Λ_ℓ, ε_ℓ)` representing scaled per-layer Lipschitz factor and per-layer benign quantization residual) or parallel lists:
  - `driftRec : Nat -> List (Nat × Nat) -> Nat` with `driftRec d0 [] = d0`, `driftRec d0 ((L, e) :: rest) = driftRec (L * d0 + e) rest`.
  - `suffixProd : List (Nat × Nat) -> Nat` (product of Lipschitz factors `∏ Λ_j`).
  - `telescopicSum : List (Nat × Nat) -> Nat` with `telescopicSum [] = 0`, `telescopicSum ((L, e) :: rest) = e * suffixProd rest + telescopicSum rest`.
- Prove the **Exact Depth-L Telescopic Identity**:
  `driftRec d0 layers = d0 * suffixProd layers + telescopicSum layers`!
- Specialize at `d0 = 0`: `driftRec 0 layers = telescopicSum layers`.
- Prove **Arbitrary Depth-L Telescopic Upper Bound**: if any actual empirical drift trajectory `h` satisfies `h 0 <= d0` and `h (ℓ+1) <= Λ_ℓ * h ℓ + ε_ℓ` at every step, then `h L <= driftRec d0 layers = d0 * suffixProd layers + telescopicSum layers`!
- Prove **Composition / Depth-Splitting Theorem**:
  `driftRec d0 (pref ++ suff) = driftRec (driftRec d0 pref) suff` and `telescopicSum (pref ++ suff) = telescopicSum pref * suffixProd suff + telescopicSum suff`.
- Prove **Monotonicity** in initial drift `d0`, in per-layer Lipschitz factors `Λ_ℓ`, and in per-layer residuals `ε_ℓ`.
- Prove **Uniform Amplification & Contraction Corollaries**:
  - Uniform bound: if every `Λ_ℓ <= Λ` and `ε_ℓ <= ε`, then `telescopicSum` is bounded by `ε * geoSum Λ L` (and for `Λ = 1`, `telescopicSum <= L * ε`; for `Λ = 0`, `telescopicSum <= last ε`).
  - Multiplicative Improvement Transfer Theorem: if at every layer `r * ε_seq_ℓ <= ε_static_ℓ` (with same `Λ_ℓ`), then `r * telescopicSum seqLayers <= telescopicSum staticLayers`! (Proves per-layer drift reduction transfers linearly across arbitrary depth L!).
- Prove **Scaled Rational Depth-L Telescopic Bound** (with fixed denominator scale `S > 0`, e.g., `S = 10000`, so real floating Lipschitz factors `Λ_real ≈ Λ_num / S` satisfy exact scaled integer recurrence `S * d_{ℓ+1} <= Λ_num * d_ℓ + S * ε_ℓ`, directly usable by the real SmolLM2-360M cert emitter!).

### Section 4: Stale vs. Recalibrated Subspace Leakage Structural Inequality (~20 theorems)
- Formalize a layer with benign FP32 activation `x`, upstream drift `δ`, compiled activation `x_tilde = vadd x δ`:
  - **Nullspace Edit Leakage Inequality**:
    - A static nullspace edit `e_static` satisfies `vdot e_static x = 0`, so on drifted input `x + δ`, its leakage is `vdot e_static (vadd x δ) = vdot e_static δ` (exact identity: static nullspace leaks purely through upstream drift `δ`!).
    - A recalibrated nullspace edit `e_recal` satisfies `vdot e_recal (vadd x δ) = 0`, so its squared leakage `(vdot e_recal (vadd x δ))^2 = 0 <= (vdot e_static (vadd x δ))^2` (exact structural inequality `recalibrated_leakage <= stale_leakage`!).
    - Strict inequality when `vdot e_static δ != 0`: `0 < (vdot e_static (vadd x δ))^2`!
  - **Gram / Projection Error Recalibration Inequality**:
    - For a rank-1 or finite-sum calibration Gram objective `err(w, v) = (vdot w v - target)^2`:
      - Minimum-error recalibrated scalar/projection parameter `a_opt` against compiled input `x_tilde` achieves `err(a_opt, x_tilde) <= err(a_stale, x_tilde)` for ANY stale parameter `a_stale` (exact quadratic completion-of-squares identity: `err(a_stale) = err(a_opt) + (a_stale - a_opt)^2 * vnormSq x_tilde >= err(a_opt)`!).
  - **Multi-Layer Compounding Dominance (`PC-WSC-Seq` <= `PC-WSC-Static`)**:
    - Combining Section 3 + Section 4: if at every layer `ℓ`, `recal_err_ℓ <= stale_err_ℓ` (with shared Lipschitz upper envelope `Λ_ℓ`), then cumulative depth-`L` drift satisfies `telescopicSum seq_layers <= telescopicSum static_layers`, with strict `<` whenever at least one layer has strictly lower residual and all downstream Lipschitz factors are positive!

### Section 5: Error-Absorption Exact Identity & `OVERFIT_OBSTRUCTION` Exact Boundary (~20 theorems)
- **Error-Absorption Exact Identity**:
  - Suppose layer `ℓ` receives drifted activation `x_tilde` and upstream residual defect `r_def` (e.g., `r_def = -δ_h - W δ`).
  - For rank-1 / finite-span exact absorption (where `r_def` is aligned with / in range of calibration basis `X_cal`, i.e., `r_def = sum_i c_i * b_i` with linear map `A` calibrated so `A x_tilde = r_def`, or exact scaled rational form `D * A x_tilde = D * r_def`):
    - Exact cancellation: `vsub (vadd (W x_tilde) (A x_tilde)) (vadd (W x_tilde) r_def) = 0`, i.e., absorbed residual norm is **exact 0**!
    - Partial / ridge-damped absorption with damping factor `α / D` (`0 <= α <= D`): remaining residual is `((D - α) / D) * r_def`, whose squared norm shrinks monotonically by `(D - α)^2 / D^2 <= 1`!
- **`OVERFIT_OBSTRUCTION` Exact Boundary Theorems** (the centerpiece falsification/boundary theory!):
  1. **Orthogonal OOD Unabsorbability**: Let `A` be any minimum-norm recalibration operator supported on the calibration span (`A(v) = sum_i (vdot u_i v) * w_i` where `u_i` are calibration vectors). If an out-of-distribution test activation `v_ood` is orthogonal to every calibration vector (`∀ i, vdot u_i v_ood = 0`), then `A(v_ood) = 0` identically! Consequently, for any nonzero upstream OOD drift `r_ood`, the post-recalibration OOD error equals the unabsorbed error: `vnormSq (vsub r_ood (A v_ood)) = vnormSq r_ood` (zero absorption!).
  2. **Decomposed Test Shift Pythagorean Split**: For `v_test = v_par + v_perp` with `v_perp` orthogonal to calibration span, `A(v_test) = A(v_par)` (depends ONLY on in-span component!).
  3. **Active `OVERFIT_OBSTRUCTION` Degradation Theorem**: For any test defect `r_test` and recalibration correction `c = A(v_test)`:
     - Exact identity: `vnormSq (vsub r_test c) = vnormSq r_test - 2 * vdot r_test c + vnormSq c`.
     - Exact Obstruction Condition: whenever `2 * vdot r_test c < vnormSq c` (in particular whenever `vdot r_test c <= 0` and `vnormSq c > 0`, e.g., orthogonal or sign-inverted OOD defect!), recalibration **strictly worsens** held-out error: `vnormSq r_test < vnormSq (vsub r_test c)`!
     - Exact Non-Worsening Necessity & Sufficiency: `vnormSq (vsub r_test c) <= vnormSq r_test <-> vnormSq c <= 2 * vdot r_test c`!
  4. **Ridge-Damping Safety Envelope**: Scaling `c` by ridge factor `α / D` (`0 <= α <= D`) bounds worst-case orthogonal OOD inflation (`vdot r_test c = 0`) to `D^2 * vnormSq(r_test - (α/D) c) = D^2 * vnormSq r_test + α^2 * vnormSq c`, proving monotonic risk reduction as ridge regularization tightens (`α1 <= α2 => ood_err(α1) <= ood_err(α2)`)!

### Section 6: Zero-Extra-Bit `effective_bpw` Accounting & Concrete Certificate Checkers (~10 theorems)
- Define exact bit-budget accounting for a compiled linear layer `(M, K, t_bits, scale_bits, init_bits, mask_bits, sidechannel_bits)`:
  - `totalBits M K t_bits scale_bits init_bits side_bits := M * (init_bits + t_bits * (K / 2 - 1) + scale_bits + side_bits)`.
  - Prove `S2` (`PC-WSC-Static`) and `S3` (`PC-WSC-Seq`) with `side_bits = 0` have **identical `totalBits`** and satisfy `totalBits <= nominal_num * M * K / nominal_den` whenever the exact integer cross-multiplied inequality holds!
- Prove reflection checkers (`checkTelescopicBound`, `checkSlackRatio`, `checkBitBudget`) via `Nat.ble` -> exact `Prop` theorems with literal `[]` axioms, so standalone concrete certificates emitted from `SmolLM2-360M` measurements follow the exact same proof kernel!

## Verification Protocol Before Finishing
1. Copy `lean/` to a temporary directory `/tmp/pcwsc_seq_lean_verify_$$`, run `lake build` there (`0` warnings, `RC=0`), inspect `#print axioms` output from `VerifyAxioms` (confirm EVERY single theorem prints `does not depend on any axioms` and 100% of public theorems are covered!), and run `$HOME/.local/bin/leanchecker --fresh` on BOTH `PCWSCSeqDepthCert` AND `VerifyAxioms` (`RC=0`)!
2. Save the clean `#print axioms` log to `$HOME/Projects/expedition/studies/pc-wsc-seq/lean/axioms.log`.
3. Remove `/tmp/pcwsc_seq_lean_verify_$$` and ensure ZERO `.lake/` directory exists inside `$HOME/Projects/expedition/studies/pc-wsc-seq/`.
4. Report exact theorem count, `VerifyAxioms` coverage, `leanchecker --fresh` exit codes, and zero warnings.
