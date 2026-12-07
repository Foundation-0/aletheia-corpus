You are `swe-2-1-xhigh` executing a **Clean-Room Pure-`Init` Lean `4.36.0`** formal proof sprint on **`OpenMathLifts.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Exclusive File Ownership
- You MUST create/edit ONLY `OpenMathLifts.lean`.
- Do NOT touch `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `check_sprint_strict.py`, `LOCKED_SIGNATURES.json`, `ProbFormerShift.lean`, `WeightSpaceHolonomy.lean`, or any other file.
- Do NOT run `lake build` (sibling workers are running concurrently); test ONLY via single-file `OMP_NUM_THREADS=1 lean OpenMathLifts.lean` and temporary `#print axioms` scripts in `/tmp` (delete your `/tmp` script when done).

## Hard Purity & Anti-Vacuity Constraints
1. **ZERO `import` statements**, **ZERO `prelude`**, **ZERO `set_option`** in `OpenMathLifts.lean`.
2. **ZERO forbidden words anywhere in non-comment code:** `import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`.
3. **ZERO anonymous `section` / `end`** — use strictly named `namespace ... end ...` matching the structure below (`OpenMathLifts`, `A`, `B`, `C`, `D`).
4. **LITERAL `[]` EMPTY AXIOMS ON EVERY SINGLE THEOREM** (including every helper theorem!):
   - Every theorem MUST print `'<Name>' does not depend on any axioms` under `#print axioms`.
   - CRITICAL PITFALL IN LEAN 4.36.0 `Init`: Built-in `Int.add_comm`, `Int.add_assoc`, `Int.mul_comm`, `Int.mul_add`, `Int.sub_eq_add_neg`, etc. depend on `[propext]`! Do NOT call `Init`'s `Int.*` arithmetic lemmas! Instead, prove the handful of `Int` laws you need (for Family A `shifts_linear` and Family B `entry_range`/`diagonal`/`fooling`/`factorization`) constructively via a tiny `ZPair <-> Int` Grothendieck bridge (or direct case split on `Int.ofNat`/`Int.negSucc` using ONLY `Nat` lemmas like `Nat.add_comm`, `Nat.add_assoc`, `Nat.mul_comm`, `Nat.mul_add`), verifying EVERY helper prints `does not depend on any axioms`!
5. **ZERO warnings** from `lean OpenMathLifts.lean`.
6. **AST SIGNATURE LOCK (`daVinci-Prover`):** Include ALL definitions and ALL 40 locked theorem headers below VERBATIM (exact names, namespaces, parameter types, and statements — NEVER weaken or alter any of the 40 locked signatures!). Note: do NOT leave `#print axioms` inside `OpenMathLifts.lean`.

## Complete Locked Blueprint (`OpenMathLifts.lean`)

Read the exact architectural blueprint already written by GPT-6.2 Astra in:
`$HOME/Projects/expedition/scratch/astra_lean_devin/fusion_arch_L2.log`
(Remember: OMIT `set_option autoImplicit false` from line 14 of that blueprint because `set_option` is forbidden!)

Every single one of these 40 locked theorems MUST appear with exact header (whitespace-normalized) matching `LOCKED_SIGNATURES.json`:

### Namespace `OpenMathLifts.A` (12 locked theorems — FSTW `arXiv:1606.05050` §7 Item 4):
- `ncC_zero`, `ncC_one`, `incompatible`, `ncD_zero`, `ncD_collapse`, `trace_cycle`, `trace_discrepancy`, `shifts_linear`, `shift_left_inverse`, `shift_failure`, `weave_split`, `split_weave`

### Namespace `OpenMathLifts.B` (6 locked theorems — Friesen–Hamed–Lee–Theis `arXiv:1208.2920` §5 Q2):
- `consecutive`, `entry_range`, `diagonal`, `fooling`, `factorization`, `quadratic`

### Namespace `OpenMathLifts.C` (10 locked theorems — Zabolotskii 2020 `OEIS A061313` Hirzebruch CF):
- `a_one`, `a_even`, `a_odd`, `sb_root`, `sb_children`, `unimodular`, `canonical`, `eval_exact`, `zabolotskii`, `boundary`

### Namespace `OpenMathLifts.D` (12 locked theorems — Sloan–Szörényi–Turán `ECCC TR05-023` / *SIDMA*):
- `min_even`, `min_odd`, `chord`, `chord_eq`, `star_lower`, `star_eq`, `circ_loopless`, `circ_asymm`, `circ_total`, `circ_degrees`, `circ_admissible`, `circ_attains`

## Verification Before Finishing
1. Run `OMP_NUM_THREADS=1 lean OpenMathLifts.lean` -> MUST exit `0` with `0` warnings and empty stderr.
2. Verify EVERY `theorem` in `OpenMathLifts.lean` prints `does not depend on any axioms` via a temporary `/tmp` Lean script, then delete the `/tmp` script.
3. Verify ALL 40 locked theorem signatures in `OpenMathLifts.lean` match `LOCKED_SIGNATURES.json` (`OpenMathLifts.*` entries) and ZERO forbidden tokens appear in non-comment code.
4. Return a concise summary of theorem count, `lean` exit code, warnings, and axiom check.
