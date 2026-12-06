You are `fusion` (`GPT-6.2 Astra High` + `SWE-2.1 Medium` sidekick) proving the final **7 of 13 locked theorems** in **`WeightSpaceHolonomy.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Current Verified State
- We applied your exact two-definition kernel-purity repair to `sameIx` (using `ixRank` + `Nat.beq`) and `FourBit.consI` (using `consAux`), keeping ALL 6 original constructor equations holding by `rfl`, keeping EVERY `Lock.*` body, EVERY `FourBit.*` matrix, `compile`, `run`, and EVERY theorem header 100% identical!
- Verified live: `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` exits `0` with `0` warnings, AND all **127/127** existing theorems (including the 6 already-proved locked theorems: `affine_eval`, `affine_comp`, `edit_iff`, `lora_span`, `residual_iff`, `integer_scale`) PLUS all **13/13** `Lock.*` proposition types print `does not depend on any axioms` (literal `[]` empty axioms)!

## Remaining Work (Edit ONLY `WeightSpaceHolonomy.lean`)
Append the helper lemmas and proofs of the final **7 locked theorems** directly before `end WeightSpaceHolonomy`, matching these EXACT headers verbatim:
1. `theorem affine_chain      : Lock.affine_chain`
2. `theorem lora_left_inverse : Lock.lora_left_inverse`
3. `theorem projector_compile : Lock.projector_compile`
4. `theorem multitask         : Lock.multitask`
5. `theorem frobenius_bound   : Lock.frobenius_bound`
6. `theorem bottleneck        : Lock.bottleneck`
7. `theorem witness4          : Lock.witness4`

## Hard Constraints
- Edit ONLY `WeightSpaceHolonomy.lean`. Do NOT alter any existing definitions, `Lock.*` Props, `FourBit.*` witness definitions, or the 6 already-proved locked theorems.
- Do NOT run `lake build`; test ONLY via `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` and a temporary `/tmp` `#print axioms` script (delete the `/tmp` script when done).
- ZERO forbidden words (`import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`).
- ZERO anonymous `section` / `end`.
- **ZERO warnings** and **100% LITERAL `[]` EMPTY AXIOMS** (`does not depend on any axioms`) on EVERY theorem in `WeightSpaceHolonomy.lean` (all 13 locked theorems + every helper theorem!).
- Note for `Ix` case-splits in proofs: just like `consAux`, if `match i` on `i : Ix (n+1)` generates a `[propext]` splitter, use a general `{m : Nat} → Ix m → ...` eliminator or `Ix.casesOn` with motive over arbitrary `m` so `#print axioms` stays strictly `[]`!
- Before finishing, verify `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` -> `RC=0`, `0` warnings, AND `100%` `does not depend on any axioms` across EVERY theorem in `WeightSpaceHolonomy.lean`.
