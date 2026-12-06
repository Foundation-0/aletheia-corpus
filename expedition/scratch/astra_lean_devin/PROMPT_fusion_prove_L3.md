You are `fusion` (`GPT-6.2 Astra High` + `SWE-2.1 Medium` sidekick) executing a **Clean-Room Pure-`Init` Lean `4.36.0`** formal proof sprint on **`WeightSpaceHolonomy.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Exclusive File Ownership
- You MUST create/edit ONLY `WeightSpaceHolonomy.lean`.
- Do NOT touch `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `check_sprint_strict.py`, `LOCKED_SIGNATURES.json`, `ProbFormerShift.lean`, `OpenMathLifts.lean`, or any other file.
- Do NOT run `lake build` (sibling workers are running concurrently); test ONLY via single-file `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` and temporary `#print axioms` scripts in `/tmp` (delete your `/tmp` script when done).

## Hard Purity & Anti-Vacuity Constraints
1. **ZERO `import` statements**, **ZERO `prelude`**, **ZERO `set_option`** in `WeightSpaceHolonomy.lean`.
2. **ZERO forbidden words anywhere in non-comment code:** `import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`.
3. **ZERO anonymous `section` / `end`** — use strictly named `namespace ... end ...` matching the blueprint (`WeightSpaceHolonomy`, `ZPair`, `RatQ`, `Lock`, `FourBit`).
4. **LITERAL `[]` EMPTY AXIOMS ON EVERY SINGLE THEOREM** (including every helper theorem!):
   - Every theorem MUST print `'<Name>' does not depend on any axioms` under `#print axioms`.
   - Avoid `propext`, `Quot.sound`, `Classical.choice`, `simp`, `omega`, `decide`, `funext`, and avoid `Init`'s `Int.*` arithmetic lemmas (they pull in `[propext]`!). Note that `WeightSpaceHolonomy` uses `ZPair`, `RatQ`, and `Ix n` directly over `Nat` arithmetic, making literal `[]` empty axioms clean and direct!
5. **ZERO warnings** from `lean WeightSpaceHolonomy.lean` (no unused variables, no linter warnings).
6. **AST SIGNATURE LOCK (`daVinci-Prover`):** Implement YOUR OWN locked architectural blueprint from:
   `$HOME/Projects/expedition/scratch/astra_lean_devin/fusion_arch_L3.log`
   (Remember: OMIT `set_option autoImplicit false` from line 15 of that blueprint because `set_option` is forbidden!)
   Preserve ALL shared kernel definitions, `Lock.*` Prop definitions, `FourBit.*` witness definitions, and ALL 13 locked theorem headers VERBATIM:
   - `WeightSpaceHolonomy.affine_eval : Lock.affine_eval`
   - `WeightSpaceHolonomy.affine_comp : Lock.affine_comp`
   - `WeightSpaceHolonomy.affine_chain : Lock.affine_chain`
   - `WeightSpaceHolonomy.edit_iff : Lock.edit_iff`
   - `WeightSpaceHolonomy.lora_span : Lock.lora_span`
   - `WeightSpaceHolonomy.lora_left_inverse : Lock.lora_left_inverse`
   - `WeightSpaceHolonomy.projector_compile : Lock.projector_compile`
   - `WeightSpaceHolonomy.multitask : Lock.multitask`
   - `WeightSpaceHolonomy.residual_iff : Lock.residual_iff`
   - `WeightSpaceHolonomy.integer_scale : Lock.integer_scale`
   - `WeightSpaceHolonomy.frobenius_bound : Lock.frobenius_bound`
   - `WeightSpaceHolonomy.bottleneck : Lock.bottleneck`
   - `WeightSpaceHolonomy.witness4 : Lock.witness4`
   Do NOT weaken or alter any `Lock.*` definition, any `FourBit.*` definition, or any of the 13 theorem headers! Do NOT leave `#print axioms` inside `WeightSpaceHolonomy.lean`.

## Verification Before Finishing
1. Run `OMP_NUM_THREADS=1 lean WeightSpaceHolonomy.lean` -> MUST exit `0` with `0` warnings and empty stderr.
2. Verify EVERY `theorem` in `WeightSpaceHolonomy.lean` (all 13 main theorems + every helper theorem!) prints `does not depend on any axioms` via a temporary `/tmp` Lean script, then delete the `/tmp` script.
3. Verify zero forbidden words appear in non-comment code of `WeightSpaceHolonomy.lean`.
4. Return a concise summary of total theorem count, `lean` exit code, warnings, and axiom check.
