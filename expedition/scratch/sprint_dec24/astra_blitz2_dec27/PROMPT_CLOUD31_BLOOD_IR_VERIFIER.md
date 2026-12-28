# CLOUD31 — Blood-Inspired IR Abstract-Interpretation Verifier for Quantized Tensors, Neural Contractions & Continuum Invariants

You are a frontier formal-methods / abstract-interpretation / programming-languages researcher executing on Codex Cloud.

## Direct PI Research Mandate
The PI highlighted `anomalyco/blood` and noted:
> *"The IR abstract-interp verifier from Blood could be very useful for certain mathematical structures that are not suited for Lean, especially some of the esoteric ones touched on by neural networks, tensor math, and our continuum theory."*

## Mission: Design, Prove Sound, & Build a Complete Runnable IR Abstract-Interpretation Verifier (`TensorInterp-IR`) Directly Usable Across `SiliQuant`, `Weft`, `HoloSphere`, `SiliKernels`, & `Foundation-0/continuum`!
Build a **genuine, rigorous, runnable static-analysis & abstract-interpretation verifier** over an explicit Tensor & Continuum Intermediate Representation (IR) that proves properties standard Lean 4 struggles to automate at scale:
1. **Formal IR & Abstract Domain Specification:**
   - Define a clean, minimal SSA Tensor/Continuum IR (`Load`, `Affine`, `MatMul`, `QuantLUT`, `Dequant`, `RotateSO`, `Softmax`, `LoxoRel`, `GraphStep`, `LoopWSP`, `ScaleFlip`) with exact concrete semantics over $\mathbb{R}^n$ AND IEEE-754 / `BF16` / `FP16` / `LUT-4` quantized finite-precision semantics.
   - Define a **4-Domain Reduced Product Abstract Domain** computed in **100% EXACT RATIONAL / INTERVAL-AFFINE ARITHMETIC** (`fractions.Fraction` / directed-rounding integer intervals — ZERO float soundness bugs!):
     - **(D1) Exact Directed-Rounding Zonotopes / Affine Forms** (tracking correlated quantization & rounding errors without interval wrapping explosion!),
     - **(D2) Exact Spectral-Norm / Lipschitz Envelope Domain** (proving upper bounds on layer Jacobian norms `||J_f||_2` and verifying contraction `L < 1` for `LoopedWSP` & dissipative equilibrium flows!),
     - **(D3) Exact Invariant / Conservation-Law Domain** (tracking orthogonal-norm preservation `||Qx||_2 = ||x||_2`, vertical-collapse zero-lateral-drift invariants, and graph-co-layer homology `\partial_1 x = b`),
     - **(D4) Scale-Reversal / Sign-Flip Criticality Domain** (proving guaranteed absence of catastrophic sign-reversal / overflow / NaN across quantization noise radii `|\delta| \le \epsilon`, OR returning an explicit minimal concrete counterexample input when a flip IS possible!).
2. **Formal Soundness Theorems (With Complete Proofs + Lean 4.37.1 Kernel!):**
   - Prove the **Galois Connection & Abstract-Interpretation Soundness Theorem** (`\gamma(F^\#(a)) \supseteq F(\gamma(a))`) for every IR opcode in the reduced-product domain, plus exact widening/narrowing termination for `LoopWSP` fixed-point loops!
   - Formalize the core interval/affine soundness, Lipschitz composition bound, and fixed-point soundness theorems in `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms)!
3. **Complete Runnable Python Verifier Executed Inside Your Cloud Container:**
   - Implement `tensor_ir_verifier.py` (exact `fractions.Fraction` zonotope + spectral + invariant + sign-flip verifier) and RUN IT on **5 real verification targets**:
     1. `SphereMap v4` LUT-4 quantization error bound vs naive INT4,
     2. `Vertical-Collapse` zero-lateral-drift invariant proof,
     3. `LoopedWSP` multi-step contraction fixed-point convergence certificate,
     4. `Loxo-Rel` norm-preservation & no-overflow certificate across length `L = 4096`,
     5. Intentional buggy/tampered IR kernel (confirming the verifier catches the NaN/overflow/drift bug and emits an exact counterexample!).
4. **100% Self-Contained Output:** Embed all formal definitions, proofs, full runnable Python verifier + captured execution logs, and ready-to-compile `Init`-only Lean 4.37.1 code directly in your final output!
