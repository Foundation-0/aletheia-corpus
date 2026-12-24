# DEEP SUMMARY — `openai/math` PR #10 (Family 386)
**2026-12-20 · Mistral Vibe · `openai/math` (21,483★, Apache-2.0)**
## Claims (4 manuscripts + ~23,600 Lean files, ~3.59M lines, merged in ~45s)
- **Weak BSD/ℚ** — rank = ord_{s=1} L (`weakBSD`); **leading coefficient NOT proved**
- **Sha finiteness** — E/ℚ + AbVar/number fields
- **Elliptic RH** — zeros on Re(s)=1 (m=1 only; paper claims Symᵐ)
- **Tate divisors** — dim≤2/finite fields (Lean); paper claims arbitrary dim
- **Full function-field BSD** — rank + leading coeff + Sha
## Kernel Audit
- **ZERO** `sorry`/`axiom`/`native_decide`/`unsafe`/`extern` in 23,628 solution files
- 6 `sorry`s only in `ComparatorChallenges/` headers (by design)
- Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`
- **NOT independently compiled** — author: *"I did not run Lean or Comparator locally"*
- Toolchain: Lean `v4.34.1`, Mathlib `d13f23b7`, ~50 deps
## CRITICAL Finding
CONTENTS.md claims *"resolves BSD in its Millennium Prize formulation"* — **overstated**. Lean proves only **Weak BSD** (rank equality). Leading coefficient formula (second half of Millennium BSD) explicitly *"undetermined in general"* (PR body).
## Other Caveats
- Sha via continuous cohomology H¹/discrete topology — appears standard
- Tate/function-field theorems use `∃ P:Picard, ∃ T:Kummer` — potential vacuity
- Self-merged ~45s; 2 empty approvals; 0 comments; PR #2 auto-locks
## SOP-19 Interposition: 3/7 Pillars
`pure_math_formal` (3), `historical_heritage` (1), `optimization_quantization` (1). Top RAG: Track S93.
## SOP-22 Top Unlocks
- **U-3a CRITICAL:** Kernel-compile 23,600 files — nobody has done this
- **U-3c HIGH:** Audit `Picard`/`Kummer` definitions for vacuity
- **U-1a HIGH:** Full BSD leading coefficient over ℚ — #1 open gap
- **U-1d HIGH:** PR#10 rank + Family 002 coefficient fusion
## SHAs (before 7.8 GB cleanup)
PR `da599f2c` · Merge `25d68c07` · Base `d8a83e95` · Mathlib `d13f23b7`
## Siblings #1–#9 (unverified)
VP≠VNP (#5), ω=9/4 (#6), exotic S⁴ (#7), extended RH+Schanuel+abc (#8), Beal+FLT (#9)
