You are GPT-6.2 Astra + SWE-2.1, architecting a standalone Pure-`Init` Lean `4.36.0` formalization module `WeightSpaceHolonomy.lean` (ZERO imports, ZERO Mathlib, ZERO external packages, ZERO `Float`, ZERO `sorry`/`axiom`/`native_decide`/`unsafe`, targeting LITERAL `[]` empty axioms on every theorem — avoiding `propext`, `Quot.sound`, `Classical.choice`, `simp`, `omega`, `decide`, `funext` by using a minimal self-contained constructive `Nat` + Grothendieck `ZPair <-> Int` + `RatQ` + parametric `Mat` kernel with pointwise equality `MatEq`).

We are applying `daVinci-Prover` AST signature-locking: design the exact non-trivial target definitions and theorem signatures FIRST, before writing proofs, so no statement can be weakened or tautologized.

## Mathematical Target L3: Weight-Space Intertwiner Compilation, Subspace Orthogonal Non-Interference, Low-Bit Quantized Intertwiner Commutation & Bottleneck Holonomy Extensions

Context: Extends `hbri-platos-key`'s Pure-`Init` Lean `4.36.0` `HBRIIntertwiner.lean` (which formalized balanced whitening, CSR sparse edits, and unquantized hub bottleneck holonomy) into **exact discrete/rational weight-space programming, rank-`r` LoRA orthogonal subspace surgery, low-bit quantized intertwiner commutation, and quantized bottleneck holonomy**.

Design **8–12 genuinely non-trivial universal theorems** (plus a concrete non-trivial 4-bit `[-8, 7]` quantized rank-1 LoRA + intertwiner + holonomy witness!) organized into 4 clean sections:

1. **Section 1 — Weight-Space Compilation & Deep Affine Intertwiner Closure:**
   - Parametric affine layer `AffineLayer m n := (W : QMat m n, b : QVec m)` and intertwiner pair `(S : QMat n' n, T : QMat m' m)` intertwining `(W, b)` to `(W', b')` via `T * W == W' * S` and `T * b == b'`.
   - Prove:
     - **Affine Intertwiner Evaluation Soundness:** `T (W x + b) == W' (S x) + b'` for all `x`.
     - **Arbitrary-Depth Composition Closure:** Composing two intertwined affine layers preserves intertwining `(S, T2)` across `W2 (W1 x + b1) + b2`, and inductively across an arbitrary `List` / chain of `L` layers!
     - **Compiled Weight-Edit Commutation Characterization:** For an intertwined base layer `(W, b)` (`T W == W' S`, `T b == b'`), an edited layer `(W + dW, b + db)` intertwines to `(W' + dW', b' + db')` IFF the weight edit itself intertwines (`T dW == dW' S /\ T db == db'`).

2. **Section 2 — Subspace Orthogonal Non-Interference (`Delta W * U_allow = 0`) & Rank-`r` LoRA Compiler:**
   - Given protected subspace basis `U : QMat d k` (`U_allow`) and rank-`r` LoRA update `DeltaW = B * A` (`B : QMat m r`, `A : QMat r d`):
   - Prove:
     - **Rank-`r` LoRA Non-Interference Sufficiency:** If `A * U == 0`, then `(B * A) * U == 0` AND for every protected representation `x = U * c`, `(W + B * A) * x == W * x` (exact zero interference on the entire protected span!).
     - **Rank-`r` LoRA Non-Interference Necessity (Left-Invertible `B`):** If `B` admits a left inverse `L_B * B == I_r` (in particular whenever `B` is left-isometric `B^T * B == I_r`), then `(B * A) * U == 0 <-> A * U == 0`!
     - **Projector-Constrained LoRA Compiler Soundness:** Given ANY projector `P : QMat d d` fixing `U` (`P * U == U`, e.g., `P = U * U^T` when `U^T * U == I_k`), EVERY compiled LoRA factor `A_comp := A_raw * (I_d - P)` satisfies `A_comp * U == 0`, hence `(B * A_comp) * U == 0` unconditionally, AND if `W` satisfies an intertwiner restricted to `U` (`T * W * U == W' * S * U`), the edited weight `W + B * A_comp` preserves that exact intertwiner on `U`!
     - **Multi-Task Orthogonal Subspace Non-Interference (`K` tasks):** For any family of mutually orthogonal task subspaces `U_i` (`U_i^T * U_j == 0` for `i != j`) with isometric columns (`U_i^T * U_i == I_{k_i}`), compiling per-task LoRA adapters `dW_i = B_i * A_i * U_i^T` guarantees exact additive multi-task non-interference: `(sum_j dW_j) * U_i == B_i * A_i` for every task `i` (ZERO cross-task spillover!).

3. **Section 3 — Exact Low-Bit Quantized Intertwiner Commutation & Frobenius Defect Bounds:**
   - Define uniform quantized matrix `QuantMat m n := (scale : RatQ, scalePos : scale > 0, q : ZMat m n)` with dequantization `dequant Q := scale * q` and exact quantization error `E := W - dequant Q`.
   - Prove:
     - **Cohomological Quantized Intertwiner Commutation Iff Theorem:** Given intertwined unquantized layers `T * W == W' * S`, the quantized layers satisfy exact commutation `T * (dequant Q) == (dequant Q') * S` IFF the quantization residuals satisfy exact cohomological intertwiner compatibility `T * E == E' * S`! (With exact defect identity `T * (dequant Q) - (dequant Q') * S == E' * S - T * E`!)
     - **Integer-Equivariant & Scale-Matched Zero-Defect Theorem:** If `S, T` are exact integer intertwiners, `scale == scale'`, and integer quantized weights satisfy `T_Z * q == q' * S_Z`, then exact quantized intertwiner commutation holds with ZERO defect, AND quantized LoRA updates `s_W * q_W + s_D * q_B * q_A` satisfy exact non-interference on `U_allow` whenever `q_A * U_allow == 0` (independent of ALL quantization scales `s_D`!).
     - **Isometric Frobenius Defect Bound:** When `T` is left-isometric (`T^T * T == I_m`) and `S` is right-isometric (`S * S^T == I_{n'}`), prove the exact algebraic squared-Frobenius commutation defect bound:
       `frobSq (T * dequant Q - dequant Q' * S) <= 2 * frobSq E + 2 * frobSq E'` (using `frobSq (X - Y) <= 2 * frobSq X + 2 * frobSq Y` and isometric Frobenius norm invariance — ZERO square roots, ZERO floats, literal `[]` axioms!).

4. **Section 4 — Quantized Bottleneck Holonomy & Concrete 4-Bit (`[-8, 7]`) LoRA Witness:**
   - **Scale-Invariant Quantized Bottleneck Holonomy Theorem:** For any quantized hub encoder `Q_enc = (s, q_enc)` and decoder `D_dec`, for EVERY nonzero `v` with `q_enc * v == 0` (exact integer kernel vector), the quantized round-trip holonomy satisfies `normSq ((D_dec * dequant Q_enc - I) * v) == normSq v > 0` for ALL positive scales `s > 0` (quantization rescaling CANNOT cure a rank bottleneck!).
   - **Concrete 4-Bit (`[-8, 7]`) Quantized LoRA + Intertwiner + Holonomy Witness:** Explicit integer matrices with entries strictly inside `[-8, 7]` (4-bit signed symmetric grid!), e.g., `d = 4`, protected 2D subspace `U_allow`, edit 2D subspace `U_edit` orthogonal to `U_allow`, signed-permutation/Hadamard intertwiners `(S, T)`, showing simultaneously:
     (i) all quantized weights lie in `[-8, 7]`;
     (ii) exact zero cross-subspace interference `dW * U_allow == 0`;
     (iii) strictly nonzero adaptation on `U_edit` (`frobSq (dW * U_edit) > 0`);
     (iv) exact quantized intertwiner commutation `T * (dequant Q_W + dequant Q_dW) == (dequant Q_W' + dequant Q_dW') * S`;
     (v) strictly positive bottleneck holonomy error `normSq > 0` when compressed through a rank-2 quantized hub!

## Required Deliverables in Your Response (Read-Only Architectural Blueprint)
Output the complete locked Lean `4.36.0` definitions, exact locked theorem signatures for all 4 sections, concrete 4-bit witness matrices verified arithmetically, and constructive `[]`-axiom proof plan.
