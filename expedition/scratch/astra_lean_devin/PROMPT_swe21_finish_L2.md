You are `swe-2-1-xhigh` completing the remaining **19 locked theorems** (plus fixing 1 axiom leak in `C.boundary`) in **`OpenMathLifts.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Current Verified State
- `OpenMathLifts.lean` (`1,445` lines) ALREADY compiles cleanly (`OMP_NUM_THREADS=1 lean OpenMathLifts.lean` -> `RC=0`, `0` warnings, `0` forbidden tokens)!
- **21/40 locked theorems are ALREADY proved:**
  - `OpenMathLifts.A` (`12/12` DONE, all literal `[]` axioms!)
  - `OpenMathLifts.C` (`9/10` DONE: `a_one`, `a_even`, `a_odd`, `sb_root`, `sb_children`, `unimodular`, `canonical`, `zabolotskii`, `boundary` — note `C.boundary` currently depends on `[propext]`, likely from `intro h; cases h` instead of `fun h => Nat.noConfusion (Nat.succ.inj h)`!)
- **115/116** theorems already print `does not depend on any axioms` (`[]`).

## Remaining Work (Edit ONLY `OpenMathLifts.lean`)
1. Fix `OpenMathLifts.C.boundary` so it has literal `[]` empty axioms (`does not depend on any axioms`).
2. Prove the remaining **19 locked theorems** verbatim matching `LOCKED_SIGNATURES.json` (and Astra's proof route in `$HOME/Projects/expedition/scratch/astra_lean_devin/fusion_arch_L2.log`):
   - In `namespace C` (1 remaining): `eval_exact`
   - In `namespace B` (6 remaining): `consecutive`, `entry_range`, `diagonal`, `fooling`, `factorization`, `quadratic`
   - In `namespace D` (12 remaining): `min_even`, `min_odd`, `chord`, `chord_eq`, `star_lower`, `star_eq`, `circ_loopless`, `circ_asymm`, `circ_total`, `circ_degrees`, `circ_admissible`, `circ_attains`
3. **CRITICAL CONSTRAINTS:**
   - Do NOT touch any file other than `OpenMathLifts.lean`. Do NOT run `lake build`.
   - Do NOT alter any existing locked definitions or locked theorem signatures (`0` signature drift against `LOCKED_SIGNATURES.json`).
   - ZERO forbidden words (`import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`).
   - For Family B (`Int` arithmetic in `entry_range`, `diagonal`, `fooling`, `factorization`), remember `Init`'s `Int.add_comm`/`Int.mul_comm`/`Int.add_assoc`/`Int.mul_add` depend on `[propext]`! Notice `entry_range`, `diagonal`, `fooling` only operate on values in `{-1, 0, 1}` (finite case splits on `u ∈ {0, 1}` and `v ∈ {-1, 0}` reduce by `rfl`!), and for `factorization` (`sumZ (4 * m) ...`), `L m k t` is `0` or `1`, so you only need `0 + x = x`, `x + 0 = x`, `0 * x = 0`, `1 * x = x`, and `(a + c) + (b - c) = a + b` on small `Int` values (`a ∈ {0, 1}, b, c ∈ {-1, 0}`) — ALL provable in 3 lines by case split on `Int.ofNat`/`Int.negSucc` or the 2-value range of `u, v`, with **LITERAL `[]` ZERO AXIOMS**!
   - Before finishing, run `OMP_NUM_THREADS=1 lean OpenMathLifts.lean` (`RC=0`, `0` warnings) AND verify EVERY SINGLE `theorem` in `OpenMathLifts.lean` prints `does not depend on any axioms` via a temporary `/tmp` script (delete the `/tmp` script when done).
