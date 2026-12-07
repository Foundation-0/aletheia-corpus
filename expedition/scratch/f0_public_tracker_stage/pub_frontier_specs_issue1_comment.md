Two independently audited Pure-`Init` Lean 4.36.0 modules (`0` blocking findings, `0` warnings, `leanchecker --fresh` passing, literal empty axiom footprint `[]` on every theorem) are cleared for promotion into `Foundation-0/aletheia-frontier-specs` on top of the current `38/38` baseline:

- **`ProbFormerShift.lean` (`259` theorems, `25` signature-locked):** constructive `ZPair` / `RatQ` foundations, exact variance-shift decomposition and positive-definiteness obstruction, concrete counterexamples, and repaired shift/scale-invariant `Q`/`K`-factorised variance bounds.
- **`WeightSpaceHolonomy.lean` (`167` theorems, `13` signature-locked):** exact matrix intertwiner composition over arbitrary-depth chains, orthogonal LoRA compilation, quantized commutation residuals with root-free isometric Frobenius bounds, scale-invariant bottleneck holonomy, and a concrete signed 4-bit witness.

Total ready to land here: **`426` additional zero-axiom Pure-`Init` Lean 4.36.0 theorems** (bringing the repository from `38` to `464` theorems once a clean promotion PR is opened and CI passes).
