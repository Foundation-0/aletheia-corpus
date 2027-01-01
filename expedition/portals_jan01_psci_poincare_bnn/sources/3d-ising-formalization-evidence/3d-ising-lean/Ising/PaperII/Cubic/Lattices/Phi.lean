import Ising.PaperII.Cubic.Lattices.Translate

/-!
# The formal reduced pressures `Φ_d` and the isotropic series `F₃`, `H₃`, `G₃` (stage AB)

`manuscript/cubic_ising_ams.tex`, Definition 2.4 (tex 255-281).

* `cubAB_orbitLam`, `cubAB_orbitAlpha`, `cubAB_orbitSpan`: `λ`, `α` and the spans are constant on
  translation classes and descend to `cubAB_Orbit d`.
* `cubAB_IsCEClass c`: the class `c` consists of nonempty connected even multiplicities.
* `cubAB_Phi d`: the formal reduced pressure
  `Φ_d(t) = Σ_{[ν]} λ(ν) ∏_i t_i^{α_i(ν)} ∈ ℚ[[t_1, …, t_d]]`, the sum over the translation classes
  of nonempty connected even edge multiplicities, taken coefficientwise: the coefficient of `t^α`
  is the (finite, `cubAB_finite_classes`) sum of `λ([ν])` over the classes with `α([ν]) = α`.
* `cubAB_Phi3 = Φ₃(t₁, t₂, t₃)`, `cubAB_Phi2 = Φ₂(t₁, t₂)`; `cubAB_F3 = F₃(z) = Φ₃(z, z, z)`,
  `cubAB_H3 = dF₃/dz`, `cubAB_G3 = exp F₃`, `cubAB_h n = [zⁿ] H₃`, `cubAB_E n = [zⁿ] z H₃`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The connected coefficient of a translation class, `λ([ν]) = λ(ν)` (`λ` is translation
invariant, `cubAB_lam_translate`). -/
def cubAB_orbitLam {d : ℕ} : cubAB_Orbit d → ℚ :=
  Quotient.lift cubAB_lam fun a _ hab ↦ by
    obtain ⟨w, rfl⟩ := hab
    exact (cubAB_lam_translate w a).symm

/-- The directional degrees of a translation class, `α([ν]) = α(ν)`. -/
def cubAB_orbitAlpha {d : ℕ} : cubAB_Orbit d → Fin d →₀ ℕ :=
  Quotient.lift cubAB_alpha fun a _ hab ↦ by
    obtain ⟨w, rfl⟩ := hab
    exact (cubAB_alpha_translate w a).symm

/-- The spans of a translation class, `s_i([ν]) = s_i(ν)`. -/
def cubAB_orbitSpan {d : ℕ} : cubAB_Orbit d → Fin d → ℕ :=
  Quotient.lift (fun ν i ↦ cubAB_span ν i) fun a _ hab ↦ by
    obtain ⟨w, rfl⟩ := hab
    funext i
    exact (cubAB_span_translate w a i).symm

/-- The class `c` is the translation class of a nonempty connected even edge multiplicity. -/
def cubAB_IsCEClass {d : ℕ} (c : cubAB_Orbit d) : Prop :=
  ∃ ν : cubAB_Bond d →₀ ℕ, (⟦ν⟧ : cubAB_Orbit d) = c ∧ ν ≠ 0 ∧ cubAB_IsConn ν ∧ cubAB_IsEven ν

open Classical in
/-- **Definition 2.4** (tex 255-266): the formal reduced pressure
`Φ_d(t) = Σ_{[ν]} λ(ν) ∏_{i} t_i^{α_i(ν)}`, the sum over translation classes of nonempty connected
even edge multiplicities of `𝕃_d`, coefficientwise: `[t^α] Φ_d = Σ_{[ν], α(ν) = α} λ(ν)`. -/
def cubAB_Phi (d : ℕ) : MvPowerSeries (Fin d) ℚ := fun α ↦
  ∑ᶠ c : cubAB_Orbit d,
    if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then cubAB_orbitLam c else 0

/-- The formal reduced pressure `Φ₃(t₁, t₂, t₃)` of the cubic lattice. -/
def cubAB_Phi3 : MvPowerSeries (Fin 3) ℚ := cubAB_Phi 3

/-- The formal reduced pressure `Φ₂(t₁, t₂)` of the square lattice. -/
def cubAB_Phi2 : MvPowerSeries (Fin 2) ℚ := cubAB_Phi 2

/-- The isotropic specialisation `F₃(z) = Φ₃(z, z, z)`. -/
def cubAB_F3 : PowerSeries ℚ := MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) cubAB_Phi3

/-- The formal energy `H₃(z) = dF₃/dz`. -/
def cubAB_H3 : PowerSeries ℚ := PowerSeries.derivative cubAB_F3

/-- `G₃(z) = exp F₃(z)` (`F₃` has constant term `0`). -/
def cubAB_G3 : PowerSeries ℚ := (PowerSeries.exp ℚ).subst cubAB_F3

/-- The energy coefficient `h_n = [zⁿ] H₃(z)`. -/
def cubAB_h (n : ℕ) : ℚ := PowerSeries.coeff n cubAB_H3

/-- The Euler coefficient `E_n = [zⁿ] z H₃(z)`. -/
def cubAB_E (n : ℕ) : ℚ := PowerSeries.coeff n (PowerSeries.X * cubAB_H3)

/-- `λ([ν]) = λ(ν)`. -/
@[simp] theorem cubAB_orbitLam_mk {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_orbitLam (⟦ν⟧ : cubAB_Orbit d) = cubAB_lam ν := rfl

/-- `α([ν]) = α(ν)`. -/
@[simp] theorem cubAB_orbitAlpha_mk {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_orbitAlpha (⟦ν⟧ : cubAB_Orbit d) = cubAB_alpha ν := rfl

/-- `s([ν]) = s(ν)`. -/
@[simp] theorem cubAB_orbitSpan_mk {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_orbitSpan (⟦ν⟧ : cubAB_Orbit d) = fun i ↦ cubAB_span ν i := rfl

end

end Ising3D
