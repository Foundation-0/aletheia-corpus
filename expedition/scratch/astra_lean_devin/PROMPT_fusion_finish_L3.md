You are `fusion` (`GPT-6.2 Astra High` + `SWE-2.1 Medium` sidekick) completing all **13 locked theorems** in **`WeightSpaceHolonomy.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Current Verified State
- `WeightSpaceHolonomy.lean` (`1,087` lines) ALREADY compiles cleanly (`OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` -> `RC=0`, `0` warnings, `0` forbidden tokens)!
- ALL **67/67** foundation theorems (scalar `Nat`, `ZPair`, `RatQ` ring/order, and matrix helpers) ALREADY print `does not depend on any axioms` (literal `[]` empty axioms)!
- ALL shared definitions, `Lock.*` Prop specifications, and `FourBit.*` 4-bit witness matrices are ALREADY in place and clean!

## Remaining Work (Edit ONLY `WeightSpaceHolonomy.lean`)
Append the matrix algebra lemmas (if any still needed) and prove ALL **13 locked theorems** directly before `end WeightSpaceHolonomy`, preserving every `Lock.*` definition, every `FourBit.*` definition, and all 13 locked theorem headers VERBATIM:
1. `theorem affine_eval       : Lock.affine_eval`
2. `theorem affine_comp       : Lock.affine_comp`
3. `theorem affine_chain      : Lock.affine_chain`
4. `theorem edit_iff          : Lock.edit_iff`
5. `theorem lora_span         : Lock.lora_span`
6. `theorem lora_left_inverse : Lock.lora_left_inverse`
7. `theorem projector_compile : Lock.projector_compile`
8. `theorem multitask         : Lock.multitask`
9. `theorem residual_iff      : Lock.residual_iff`
10. `theorem integer_scale     : Lock.integer_scale`
11. `theorem frobenius_bound   : Lock.frobenius_bound`
12. `theorem bottleneck        : Lock.bottleneck`
13. `theorem witness4          : Lock.witness4`

## Hard Constraints
- Edit ONLY `WeightSpaceHolonomy.lean`. Do NOT touch any other file. Do NOT run `lake build`.
- Do NOT alter or weaken ANY existing definition, `Lock.*` Prop, `FourBit.*` witness, or theorem header!
- ZERO forbidden words (`import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`).
- ZERO anonymous `section` / `end`.
- **ZERO warnings** and **100% LITERAL `[]` EMPTY AXIOMS** (`does not depend on any axioms`) on EVERY SINGLE theorem (all 13 locked theorems + every helper theorem!).
- Refer to your own proof plan in `$HOME/Projects/expedition/scratch/astra_lean_devin/fusion_arch_L3.log` lines 511-529 (`frobSq X = diagSum (Xᵀ X) = diagSum (X Xᵀ)` for `frobenius_bound`, constructor case-split + congruence for `witness4`, etc.).
- Before finishing, run `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` (`RC=0`, `0` warnings) AND verify EVERY theorem prints `does not depend on any axioms` via a temporary `/tmp` script (delete the `/tmp` script when done).
