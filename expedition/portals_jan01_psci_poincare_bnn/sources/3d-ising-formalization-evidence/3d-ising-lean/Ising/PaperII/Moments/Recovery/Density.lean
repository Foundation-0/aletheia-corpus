import Ising.PaperII.Moments.Recovery.ZeroFree
import Ising.PaperII.Moments.Recovery.CatalanBound

/-!
# Stage ExAF: the density `ρ` and the transform `D` of a graph of maximum degree six

Appendix "Sharper coefficient heights and exact modular recovery" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 3939 (inventory
entry J105, first three claims), for an arbitrary finite simple graph of maximum degree six (the
tori `T_L` of the paper are such graphs): "The deletion estimate (ons:zero-free-field) also gives
`|ρ_L(y, ζ)| ≤ 1/11` for `|y| = 1`, `|ζ| ≤ 1/34`, because the occupation ratio is
`R_o/(1 + R_o)`. The nonnegative coefficients of the Catalan inverse `ζ(ξ)` imply that
`|ξ| ≤ 1/37` gives `|ζ| ≤ 1/34`. Equation (field:D-transform) therefore gives
`|D_L(y, ξ)| ≤ 1/33 + 35/(33·11) < 2/11` on this domain."

* `exAF_zeta ξ`: the sum `ζ(ξ) = Σ_{n ≥ 1} Cat_n ξ^n` of the Catalan series at a complex `ξ`
  (the inverse of `ξ = ζ/(1+ζ)²`; it is used for `|ξ| ≤ 1/37`, where the series converges);
* `exAF_gasRho E y ζ`: the density `ρ(y, ζ) = (ζ/N) ∂_ζ log Q^mag(y, ζ)` of the graph `(V, E)`,
  as the quotient `Σ_S |S| t^{|S|} y^{3|S|-e(S)} / (N Q^mag)` at equal activities `a_v = y³ ζ`;
* `exAF_gasD E y ξ`: the transform `D = ζ/(1-ζ) - (1+ζ)/(1-ζ) ρ(y, ζ)`, `ζ = ζ(ξ)`, of
  (field:D-transform);
* `exAF_gasRho_norm_le`, `exAF_gasD_norm_le`: `|ρ| ≤ 1/11` for `|y| = 1`, `|ζ| ≤ 1/34`, and
  `|D| ≤ 1/33 + 35/(33·11) < 2/11` for `|y| = 1`, `|ξ| ≤ 1/37`.

Everything here is generic: no lattice object occurs.
-/

set_option autoImplicit false

namespace Ising3D

/-- The sum `ζ(ξ) = Σ_n [ξ^n] ζ · ξ^n` of the Catalan series `exAA_cat` at a complex `ξ`: the
Catalan inverse of `ξ = ζ/(1+ζ)²`. The series is summable for `|ξ| ≤ 1/37`
(`exAF_cb_summable`). -/
noncomputable def exAF_zeta (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n

/-- "`|ξ| ≤ 1/37` gives `|ζ| ≤ 1/34`" (tex 3939), and `ζ = ξ (1 + ζ)²`. -/
theorem exAF_zeta_spec (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    ‖exAF_zeta ξ‖ ≤ 1 / 34 ∧ exAF_zeta ξ = ξ * (1 + exAF_zeta ξ) ^ 2 :=
  ⟨exAF_cb_norm_le ξ hξ, exAF_cb_eq ξ hξ⟩

section graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The density `ρ(y, ζ) = (ζ/N) ∂_ζ log Q^mag(y, ζ)` of the finite graph `(V, E)` with `N`
vertices, at equal vertex activities `a_v = y³ ζ`:
`ρ = Σ_S |S| (y³ζ)^{|S|} y^{-e(S)} / (N Σ_S (y³ζ)^{|S|} y^{-e(S)})`. -/
noncomputable def exAF_gasRho (E : Finset (Sym2 V)) (y ζ : ℂ) : ℂ :=
  (∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y (fun _ ↦ y ^ 3 * ζ) S) /
    ((Fintype.card V : ℂ) * exAF_gas E y fun _ ↦ y ^ 3 * ζ)

/-- The transform `D(y, ξ) = ζ/(1-ζ) - (1+ζ)/(1-ζ) ρ(y, ζ)`, `ζ = ζ(ξ)`, of (field:D-transform)
for the finite graph `(V, E)`. -/
noncomputable def exAF_gasD (E : Finset (Sym2 V)) (y ξ : ℂ) : ℂ :=
  exAF_zeta ξ / (1 - exAF_zeta ξ) -
    (1 + exAF_zeta ξ) / (1 - exAF_zeta ξ) * exAF_gasRho E y (exAF_zeta ξ)

/-- **`|ρ(y, ζ)| ≤ 1/11` for `|y| = 1`, `|ζ| ≤ 1/34`** (tex 3939), on every finite simple graph
of maximum degree six. -/
theorem exAF_gasRho_norm_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y ζ : ℂ) (hy : ‖y‖ = 1)
    (hζ : ‖ζ‖ ≤ 1 / 34) : ‖exAF_gasRho E y ζ‖ ≤ 1 / 11 :=
  exAF_gas_density E hE hdeg y hy _ fun _ ↦ by rwa [norm_mul, norm_pow, hy, one_pow, one_mul]

/-- **`|D(y, ξ)| ≤ 1/33 + 35/(33·11) < 2/11` for `|y| = 1`, `|ξ| ≤ 1/37`** (tex 3939), on every
finite simple graph of maximum degree six. -/
theorem exAF_gasD_norm_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y ξ : ℂ) (hy : ‖y‖ = 1)
    (hξ : ‖ξ‖ ≤ 1 / 37) :
    ‖exAF_gasD E y ξ‖ ≤ 1 / 33 + 35 / (33 * 11) ∧ (1 / 33 + 35 / (33 * 11) : ℝ) < 2 / 11 :=
  exAF_cb_D_pointwise _ _ (exAF_cb_norm_le ξ hξ)
    (exAF_gasRho_norm_le E hE hdeg y _ hy (exAF_cb_norm_le ξ hξ))

end graph

end Ising3D
