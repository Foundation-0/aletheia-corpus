The parallelogram law never uses positivity. On the integer lattice `V = ℤ × ℤ` with the one-parameter family of signed quadratic forms `Q σ u = u₁² + σ u₂²`, the CAT(0) midpoint defect vanishes identically for every signature `σ` — Euclidean, degenerate, Krein alike. This study formalises that signature-free rigidity together with a signed-defect current calculus on the same lattice, then builds a verified bridge to the DAZE conserved-current and continuum-seam structures over `ℝ` and `ℂ`.

Six cross-importing modules, every proof complete, no added axioms beyond `[propext, Classical.choice, Quot.sound]`. The core calculus (`SignedDefectCalculus.lean`) needs no Mathlib; the five DAZE modules import Mathlib and are pinned to Lean `v4.36.0`.

Proved unconditionally, in Lean, with kernel-checked proofs:

- **Signature-free flat rigidity.** `midDefect σ x y z = 0` for all `σ : ℤ` and all `x y z : ℤ × ℤ`. The parallelogram identity holds in the Krein plane exactly as in the Euclidean plane; positivity is irrelevant to the algebra.
- **Conserved-current confinement (discrete and real).** A one-signed ledger with zero total flux has every entry zero, over both `ℤ` and `ℝ`. A CAT(0)-type ledger carrying a conserved current is flat.
- **Half-density norm rigidity.** For real `p > 1` and complex `s`, `‖p^{1/2-s}‖ = 1` if and only if `re s = 1/2`, with the strict inequalities on either side.
- **Julia-cell Möbius defect identity.** The defect `1 − ‖(z−r)/(1−rz)‖²` factors as `(1−r²)(1−‖z‖²)/‖1−rz‖²`, specialised to the half-density cell `r = p^{-1/2}`, `z = p^{1/2-s}`.
- **Summable current balance forces confinement.** If a prime-indexed family `η` satisfies `∑ (1 − p^{1−2σ})‖η_i‖² = 0` with at least one nonzero component, then `σ = 1/2`.
- **Schur-inlet obstruction.** At `b* = 0` the inlet equation forces `(B − Q)x = 0`; if `B − Q` is injective then `x = 0`, so a normalised inlet cannot exist.
- **Star/tripod obstruction.** No centre with three leaves at positive path distances embeds isometrically in a real inner product space. Three primes at logarithmic heights cannot form a metric star in Hilbert space.
- **Pell non-compactness.** The boost `(a,b) = (3,2)` on the Krein form `Q(−2)` preserves the signed norm exactly while the Euclidean norm of the orbit grows without bound.
- **Rouché dominance preserves the boundary map.** If `‖g(u)‖ < 1 = ‖f_d(u)‖` on the real line, the perturbed Möbius map `f_d + g` has no real zeros; the phase-velocity sign and the `−2π` full-turn limit are inherited.

What remains open — and this study does not claim otherwise:

- **The analytic hypothesis.** The confinement theorems are conditional: *if* a conserved current balance holds on a prime-indexed family, *then* `re s = 1/2`. Proving that such a balance actually holds for the zeros of the Riemann zeta function is the open analytic problem. This study formalises the algebraic consequence, not the analytic premise.
- **Infinite-prime extension.** The confinement is proved for finite index sets and summable families. The passage from finite truncations to the full Euler product remains analytic.
- **Spectral realisation.** The dissipative-inlet theorems show that a strictly dissipative operator cannot have a pseudo-Hermitian intertwiner in finite dimension. Constructing the infinite-dimensional operator realisation remains open.

All six modules compile under Lean `v4.36.0` and pass `leanchecker -v` with exit 0. Build and verification instructions are in the study `README.md`.
