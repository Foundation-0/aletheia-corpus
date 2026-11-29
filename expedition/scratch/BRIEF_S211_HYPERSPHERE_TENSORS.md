# Brief: `s211-hypersphere-tensors` — Track S211 (`EXP-Q107c` + `EXP-Q108d` + `EXP-Q108e`): Beyond-2D Tensors, Active-Pixel Clifford-Torus/Hopf Silicon & Klein $V_4$ Codon Torus

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude)
Build an exact, audited, pure-`Init` Lean `4.36.0` (0-axiom, 0-sorry) + pure-$\mathbb{Q}$ exact-rational + deterministic CPU simulation track in `$HOME/Projects/expedition/track-s211-hypersphere-tensors-torus/` uniting **Bridge 1** of Wave-26 (`$HOME/Projects/expedition/scratch/WAVE26_UNIFIED_CONVERGENCE_MAP.md`, `WAVE26_CLUSTER_A_RL_TENSORS.md`, `WAVE26_CLUSTER_BC_HYPERSPHERE_MATH.md` — inspect via bounded `rg -n` + `<=120L` slices!):

### 4 Exact Mathematical & Algorithmic Pillars to Formalize & Verify
1. **Beyond-2D Tensor Algebras & Obstructions (`EXP-Q107c`, `PI #2`):**
   - Exact **Tensor-Train (`TT`) / `Monarch-2`** equivalence & parameter/FLOP factorization identities over exact integers/rationals.
   - Exact **Even Clifford Algebra `Cl^+(3,0) \cong \mathbb{H}`** quaternion multiplication / unit-norm preservation (`N(ab) = N(a)N(b)`, Euler four-square identity) and `SU(2) -> SO(3)` double-cover homomorphism (`q v q^{-1}`).
   - **Octonion $\mathbb{O}$ Fano-Plane Non-Associativity Obstruction (Law 5 Exact Obstruction):** Constructive Cayley-Dickson octonion multiplication table over $\mathbb{Z}^8$, prove norm multiplicativity (Degen eight-square identity) AND exhibit explicit non-zero associator $[e_i, e_j, e_k] = (e_i e_j)e_k - e_i(e_j e_k) \neq 0$, formally proving why arbitrary octonion weight tensors break standard associative GEMM re-bracketing!
   - **$A_8^3$ Niemeier Root Witness (`niemeier-a8-umbral-moonshine` bridge):** Exact root-count (`3 * 72 = 216` roots in $A_8^3$), inner-product / norm-2 shell check, and structural contrast vs Leech $\Lambda_{24}$ (`0` norm-2 roots).
2. **Active-Pixel 2D Silicon $\to$ Fluid Hypersphere ($S^n$) (`EXP-Q108e`, `PI #3` & `glsl-studies`):**
   - **Exact Rational Hopf Map $S^3 \to S^2$ & Clifford Torus $T^2 = S^1 \times S^1 \hookrightarrow S^3 \subset \mathbb{R}^4$:** Using rational Pythagorean / stereographic points (`(a^2-b^2)/(a^2+b^2)`, `2ab/(a^2+b^2)`), prove exact preservation on $S^3$ (`|z_1|^2 + |z_2|^2 = 1`) and exact projection onto $S^2$ (`x^2 + y^2 + z^2 = 1`) in pure-`Init` Lean `4.36.0`!
   - **Exact Rational `Cayley 2x2` Phase Rotator (`(1-t^2)/(1+t^2), 2t/(1+t^2)`):** Prove exact $SO(2)$ orthogonality (`det = 1`, `M^T M = I`) with **ZERO norm drift over $10^4$ steps** vs naive Euler rotation blowup and FP32 drift!
   - **Deterministic CPU Spatial vs Spectral Active-Pixel Wave-Grid Prototype (`test_wavegrid_cpu`):** Compare a flat-torus active-pixel cellular wave-grid (with metric tensor $g_{ij}$ scaling, reaction-diffusion / Kuramoto coupling, and OLED-style active-wavefront clock-gating sparsity!) against a holographic spectral `Cayley 2x2` harmonic mode grid — measuring exact discrete energy conservation, active-pixel duty cycle (sparsity ratio), and geodesic distortion vs unwarped flat grid, plus R5 must-fail controls (broken wrap-around boundary, non-isometric update, inverted metric sign)!
3. **Klein $V_4$ Codon Torus Steelman (`EXP-Q108d`, `P287c` `Dr-Logvinovich`):**
   - Formalize in pure-`Init` Lean `4.36.0` & pure-$\mathbb{Q}$ Python the **verified algebraic core** of the 64-codon discrete torus $\mathbb{Z}_4^3$ under Klein four-group $V_4$ (`1056 + 1024 + 1024 + 992 = 4096`, exact rational invariants `447/512`, `1/32`, `705/256` from `WAVE26_CLUSTER_BC_HYPERSPHERE_MATH.md`), cleanly quarantining golden-ratio/`1.618`/Sauropsid numerology per Law 5!
4. **Historical-Corpus (`SOP-16`) Anchor (`Bayt al-Hikma`):**
   - Formalize Al-Biruni / classical stereographic projection exact rational circle-to-line / sphere-to-plane invariant (`u^2 + v^2 = (1+z)/(1-z)` for rational sphere points), honoring `OWN_TERMS_FIRST`!

## Mandatory Verification Gates (Zero Compromise, Learning From S208/S209!)
1. Lock `PREREGISTRATION.md` first (with `gate_verification_scope`, kill gates `KG-1..KG-4`, R5 must-fail controls).
2. **Pure-`Init` Lean `4.36.0` (`HypersphereTensorsTorus.lean` + `lakefile.toml`):**
   - Target `>= 18` substantive, non-vacuous zero-axiom theorems (`#print axioms` strictly `[]`, zero `sorry`, zero `Classical.choice`, zero `Mathlib`, zero `.lake` committed in final tree!).
   - Build in isolated tmp dir: `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`!
3. **Exact Pure-$\mathbb{Q}$ Verifier (`verify_s211_exact.py`):**
   - Use all hardened lessons from `S208`/`S209`: stateful string/comment-aware Lean lexer, `tomllib` manifest parser, strict JSON type equality (`type(a) is type(b)`), fail-closed `--check` & `--check --live-lean`, mode-conditional `STAGE1_REPORT.md` diff, `>= 15` R5 must-fail negative controls, `--test` unit suite, `3x -I` bit-identical parity!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` targeting `100%` kill rate (`0` survived!) and `audit-check "$HOME/Projects/expedition/track-s211-hypersphere-tensors-torus" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`/`mutate`!).
4. Keep context `<320K` (`<=120L` slices, clean up tmp dirs).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Lean theorem count (`N/N` pure-`Init` 0-axiom, `leanchecker --fresh` + `VerifyAxioms RC=0`), spatial vs spectral wave-grid sparsity & `Cayley 2x2` drift results, Klein $V_4$ & $\mathbb{O}$-associator verdicts
- `R5` kill count, `aletheia mutate` kill %, `3x -I` SHA-256, `audit-check` status, and file paths/SHAs
- Immediately call `swarm_wait` in the same final turn.
