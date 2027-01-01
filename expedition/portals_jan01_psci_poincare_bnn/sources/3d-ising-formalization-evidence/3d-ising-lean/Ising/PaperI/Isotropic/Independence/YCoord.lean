import Ising.Shared.Theta.Growth.TransportCoefficients
import Ising.Shared.Isotropic.Extraction.Main
import Ising.Shared.Isotropic.Lemmas.Main

/-!
# Section "The derivative fields of the Ising unit" in the coordinate `y`

Statements of the combined manuscript (`ising_obstructions_combined.tex`, from equation `eq:ab`
to equation `eq:trunc-gauge`) in the coordinate `y = z/(1+z)` in which the manuscript writes
them; the library proves their `z`-coordinate forms. Here `Ω = F₂⸨y⸩`, `𝔽 = F₂(y)`,
`φ(y) = y/(1+y)` (`artTower_Phi`), `s̃ = s ∘ φ` (`artTowerC4_s`), `Ỹ = Θ(s̃)` (`artTowerC4_Y`),
`U = 𝔍(φ)⁷` (`artTower_Uy`), `L_N = F₂(y)(a_j(U) : j < N)` (`artTower_Ly n`, `N = 2ⁿ`).

* `eq:ab`: `b(y) = y(1+y)³` and `a(y) = y³(1+y)` (`combQI_b`, `combQI_a`) are `Δ(s̃)` and
  `Δ(s̃³)` (`combQI_Delta_s`, `combQI_Delta_s_cube`); hence `q₀(b) = s̃`, `q₀(a) = s̃³`
  (`combQI_q0_b`, `combQI_q0_a`) and `ψ(b) Ỹ = 1`, `ψ(a) Θ(s̃³) = 1`.
* `eq:psia`: `ψ(a) = (1+y) ψ(b)³` (`combQI_psi_a`) and
  `f = (1+y)⁻¹ ψ(b)⁻¹ D(s̃)³ D(s̃³)⁹` for `f(y) = 𝔍(y/(1+y))` (`combQI_f_eq`).
* `F₂(y)(a_j(ψ∘a) : j < d) = F₂(y)(a_j(ψ∘b) : j < d) = L_d` (`combQI_jetField_psi`).
* `eq:actualfield` as one equality: `L_N = F₂(y) · K_N` with `x = b(y)`, i.e.
  `artTower_Ly n = thetaTowerField (q₀ ∘ b) n` (`combQI_Ly_eq_thetaField`).
* `eq:Ugauge` in `y` (`combQI_Ugauge_y`) with the manuscript's exponents, and its case `d = 1`,
  `U = (1+y)⁻¹⁰ ψ(b)⁻¹⁷ Ξ₁⁸` with `V_1 = 1` (`combQI_V_zero`, `combQI_Ugauge_y_one`).
* `eq:trunc-gauge` with the explicit `A_d^* = (1+y)^{-7+9λ_d} V_d(b)³ V_d(a)⁹ ∈ L_d^*`
  (`combQI_Astar`, `combQI_Astar_mem`, `combQI_trunc_gauge`, and `combQI_trunc_gauge_inv` with
  the inverse series `𝒯_B⁻¹`), from the gauge relation `U = A_d^* Ỹ^{7+10μ_d} Ξ^{8d}`
  (`combQI_gauge_Astar`, `combQI_nu_gauge_Astar`).

The series `V_d ∈ 1 + x F₂⟦x⟧` of the manuscript is `thetaTowerV n ∘ q₀` (`thetaTowerV n` is a
series in the nome `q`), so `V_d(b(y)) = thetaTowerV n ∘ s̃` and `V_d(a(y)) = thetaTowerV n ∘ s̃³`
(`combQI_Vd_b`, `combQI_Vd_a`). Negative exponents are moved to the other side of the
identities; the library exponents are `7 + 3μ_d = -(−7 + 9λ_d)` and `7 + 10μ_d = -c_d`
(`combQI_exponents`).
-/

open PowerSeries

set_option autoImplicit false

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The polynomials `a`, `b` and the two modular arguments (`eq:ab`) -/

/-- `b(y) = y(1+y)³` (equation `eq:ab`), as a power series. -/
noncomputable def combQI_b : (ZMod 2)⟦X⟧ := X * (1 + X) ^ 3

/-- `a(y) = y³(1+y)` (equation `eq:ab`), as a power series. -/
noncomputable def combQI_a : (ZMod 2)⟦X⟧ := X ^ 3 * (1 + X)

/-- `Θ(s̃³) = E(s̃³)³`, the series `Y_a` in the coordinate `y` (`ψ(a)⁻¹`). -/
noncomputable def combQI_Ya : (ZMod 2)⟦X⟧ := modTwoComp thetaTowerJacobi (artTowerC4_s ^ 3)

/-- `b(0) = 0`. -/
theorem combQI_b_constantCoeff : constantCoeff combQI_b = 0 := by
  rw [combQI_b, map_mul, constantCoeff_X, zero_mul]

/-- `a(0) = 0`. -/
theorem combQI_a_constantCoeff : constantCoeff combQI_a = 0 := by
  rw [combQI_a, map_mul, map_pow, constantCoeff_X, zero_pow three_ne_zero, zero_mul]

/-- `s̃³` has no constant term. -/
theorem combQI_s_cube_constantCoeff : constantCoeff (artTowerC4_s ^ 3) = 0 := by
  rw [map_pow, artTowerC4_s_constantCoeff, zero_pow three_ne_zero]

/-- Composition is multiplicative in the outer series: `(f g) ∘ h = (f ∘ h)(g ∘ h)`. -/
theorem combQI_comp_mul (f g h : (ZMod 2)⟦X⟧) (hh : constantCoeff h = 0) :
    modTwoComp (f * g) h = modTwoComp f h * modTwoComp g h := by
  rw [← modTwoGauge_substHom_apply h hh, ← modTwoGauge_substHom_apply h hh,
    ← modTwoGauge_substHom_apply h hh, map_mul]

/-- Composition commutes with powers of the outer series: `f^k ∘ h = (f ∘ h)^k`. -/
theorem combQI_comp_pow (f h : (ZMod 2)⟦X⟧) (hh : constantCoeff h = 0) (k : ℕ) :
    modTwoComp (f ^ k) h = modTwoComp f h ^ k := by
  rw [← modTwoGauge_substHom_apply h hh, ← modTwoGauge_substHom_apply h hh, map_pow]

/-- `X ∘ h = h`. -/
theorem combQI_comp_X (h : (ZMod 2)⟦X⟧) (hh : constantCoeff h = 0) : modTwoComp X h = h := by
  rw [← modTwoGauge_substHom_apply h hh, modTwoSubstHom_X]

/-- `(1 + X) ∘ h = 1 + h`. -/
theorem combQI_comp_one_add_X (h : (ZMod 2)⟦X⟧) (hh : constantCoeff h = 0) :
    modTwoComp (1 + X) h = 1 + h := by
  rw [← modTwoGauge_substHom_apply h hh, map_add, map_one, modTwoSubstHom_X]

/-- `1 ∘ h = 1`. -/
theorem combQI_comp_one (h : (ZMod 2)⟦X⟧) (hh : constantCoeff h = 0) : modTwoComp 1 h = 1 := by
  rw [← modTwoGauge_substHom_apply h hh, map_one]

/-- `(1 + φ)(1 + y) = 1` for `φ = y/(1+y)` in characteristic two. -/
theorem combQI_one_add_Phi_mul : (1 + artTower_Phi) * (1 + X) = 1 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
  linear_combination artTower_Phi_mul + X * h2

/-- `s̃³ = s³ ∘ φ`. -/
theorem combQI_s_cube_eq : artTowerC4_s ^ 3 = modTwoComp (modTwoS ^ 3) artTower_Phi := by
  rw [combQI_comp_pow _ _ artTower_Phi_constantCoeff, artTowerC4_s]

/-- `Θ(s̃³) = Y_a ∘ φ`. -/
theorem combQI_Ya_eq : combQI_Ya = modTwoComp thetaTowerYa artTower_Phi := by
  rw [combQI_Ya, thetaTowerYa, artTowerC4_comp_assoc _ _ _ modTwoGauge_S_cube_constantCoeff
    artTower_Phi_constantCoeff, combQI_s_cube_eq]

/-- `Θ(s̃³)` has constant coefficient `1`. -/
theorem combQI_Ya_constantCoeff : constantCoeff combQI_Ya = 1 := by
  rw [combQI_Ya, modTwoGauge_comp_constantCoeff _ _ combQI_s_cube_constantCoeff,
    thetaTowerField_jacobi_constantCoeff]

/-- **`E₃³ = (1+y)⁻¹ E₁⁹`** in the form `(1+y) Θ(s̃³) = Θ(s̃)³` (`E³ = Θ` modulo two; from
`Y_a = (1+z) Y³` and `1 + z = (1+y)⁻¹`). -/
theorem combQI_Ya_rel : (1 + X) * combQI_Ya = artTowerC4_Y ^ 3 := by
  have h := congrArg (fun f ↦ modTwoComp f artTower_Phi) thetaTower_Y_rel.1
  simp only [combQI_comp_mul _ _ _ artTower_Phi_constantCoeff,
    combQI_comp_pow _ _ artTower_Phi_constantCoeff,
    combQI_comp_one_add_X _ artTower_Phi_constantCoeff] at h
  rw [← combQI_Ya_eq, ← artTowerC4_Y_eq] at h
  rw [h]
  linear_combination artTowerC4_Y ^ 3 * combQI_one_add_Phi_mul

/-- **`b(y) = Δ(s̃)`** (equation `eq:ab` with `eq:delta`; `Δ(q) = q Θ(q)⁸`). -/
theorem combQI_Delta_s : modTwoComp combI2_Delta artTowerC4_s = combQI_b := by
  rw [combQI_b, ← artTowerC4_rel, combI2_Delta,
    combQI_comp_mul _ _ _ artTowerC4_s_constantCoeff,
    combQI_comp_pow _ _ artTowerC4_s_constantCoeff, combQI_comp_X _ artTowerC4_s_constantCoeff,
    artTowerC4_Y]

/-- **`a(y) = Δ(s̃³)`** (equation `eq:ab` with `eq:delta`). -/
theorem combQI_Delta_s_cube : modTwoComp combI2_Delta (artTowerC4_s ^ 3) = combQI_a := by
  have h := congrArg (fun f ↦ modTwoComp f artTower_Phi) thetaTower_Y_rel.2.2
  simp only [combQI_comp_mul _ _ _ artTower_Phi_constantCoeff,
    combQI_comp_pow _ _ artTower_Phi_constantCoeff,
    combQI_comp_one_add_X _ artTower_Phi_constantCoeff,
    combQI_comp_X _ artTower_Phi_constantCoeff] at h
  rw [← combQI_Ya_eq, ← artTowerC4_s] at h
  rw [combQI_a, combI2_Delta, combQI_comp_mul _ _ _ combQI_s_cube_constantCoeff,
    combQI_comp_pow _ _ combQI_s_cube_constantCoeff,
    combQI_comp_X _ combQI_s_cube_constantCoeff, ← combQI_Ya]
  have h1 := combQI_one_add_Phi_mul
  have h2 := artTower_Phi_mul
  calc artTowerC4_s ^ 3 * combQI_Ya ^ 8
      = artTowerC4_s ^ 3 * combQI_Ya ^ 8 * ((1 + artTower_Phi) * (1 + X)) ^ 4 := by
        rw [h1, one_pow, mul_one]
    _ = (artTowerC4_s ^ 3 * combQI_Ya ^ 8 * (1 + artTower_Phi) ^ 4) * (1 + X) ^ 4 := by ring
    _ = (artTower_Phi * (1 + X)) ^ 3 * (1 + X) := by rw [h]; ring
    _ = X ^ 3 * (1 + X) := by rw [h2]

/-- `q₀ ∘ Δ = x`: `q₀` is the two-sided compositional inverse of `Δ`. -/
theorem combQI_q0_Delta : modTwoComp combI2_q0 combI2_Delta = X := by
  have hu : IsUnit (coeff 1 combI2_Delta) := by
    rw [combI2_Delta_coeff_one]
    exact isUnit_one
  have hS : combI2_q0 = combI2_Delta.substInvOfIsUnit hu := by
    rw [combI2_q0]
    simp only [hu, ↓reduceDIte]
  rw [hS, modTwoComp]
  exact subst_substInvOfIsUnit_left combI2_Delta combI2_Delta_constantCoeff hu

/-- **`q₀(b(y)) = s̃`**: the nome at the `b`-point. -/
theorem combQI_q0_b : modTwoComp combI2_q0 combQI_b = artTowerC4_s := by
  rw [← combQI_Delta_s, ← artTowerC4_comp_assoc _ _ _ combI2_Delta_constantCoeff
    artTowerC4_s_constantCoeff, combQI_q0_Delta, combQI_comp_X _ artTowerC4_s_constantCoeff]

/-- **`q₀(a(y)) = s̃³`**: the nome at the `a`-point. -/
theorem combQI_q0_a : modTwoComp combI2_q0 combQI_a = artTowerC4_s ^ 3 := by
  rw [← combQI_Delta_s_cube, ← artTowerC4_comp_assoc _ _ _ combI2_Delta_constantCoeff
    combQI_s_cube_constantCoeff, combQI_q0_Delta, combQI_comp_X _ combQI_s_cube_constantCoeff]

/-- `ψ Θ(q₀) = 1`. -/
theorem combQI_psi_mul : combI2_psi * modTwoComp thetaTowerJacobi combI2_q0 = 1 := by
  rw [combI2_psi]
  refine PowerSeries.inv_mul_cancel _ ?_
  rw [modTwoGauge_comp_constantCoeff _ _ combI2_q0_spec.1, thetaTowerField_jacobi_constantCoeff]
  exact one_ne_zero

/-- **`ψ(b(y)) = Θ(s̃)⁻¹`**, in the form `ψ(b) Ỹ = 1`. -/
theorem combQI_psi_b_mul : modTwoComp combI2_psi combQI_b * artTowerC4_Y = 1 := by
  have h := congrArg (fun f ↦ modTwoComp f combQI_b) combQI_psi_mul
  simp only [combQI_comp_mul _ _ _ combQI_b_constantCoeff,
    combQI_comp_one _ combQI_b_constantCoeff] at h
  rwa [artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combQI_b_constantCoeff, combQI_q0_b,
    ← artTowerC4_Y] at h

/-- **`ψ(a(y)) = Θ(s̃³)⁻¹`**, in the form `ψ(a) Θ(s̃³) = 1`. -/
theorem combQI_psi_a_mul : modTwoComp combI2_psi combQI_a * combQI_Ya = 1 := by
  have h := congrArg (fun f ↦ modTwoComp f combQI_a) combQI_psi_mul
  simp only [combQI_comp_mul _ _ _ combQI_a_constantCoeff,
    combQI_comp_one _ combQI_a_constantCoeff] at h
  rwa [artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combQI_a_constantCoeff, combQI_q0_a,
    ← combQI_Ya] at h

/-! ## Equation `eq:psia` -/

/-- **Equation `eq:psia`, first identity**: `ψ(a) = (1+y) ψ(b)³`. -/
theorem combQI_psi_a :
    modTwoComp combI2_psi combQI_a = (1 + X) * modTwoComp combI2_psi combQI_b ^ 3 := by
  have h1 := combQI_psi_a_mul
  have h2 := combQI_psi_b_mul
  have h3 := combQI_Ya_rel
  linear_combination
    (-(modTwoComp combI2_psi combQI_a) * ((modTwoComp combI2_psi combQI_b * artTowerC4_Y) ^ 2 +
      modTwoComp combI2_psi combQI_b * artTowerC4_Y + 1)) * h2 -
    modTwoComp combI2_psi combQI_a * modTwoComp combI2_psi combQI_b ^ 3 * h3 +
    (1 + X) * modTwoComp combI2_psi combQI_b ^ 3 * h1

/-- **Equation `eq:psia`, second identity**: `f = (1+y)⁻¹ ψ(b)⁻¹ D(s̃)³ D(s̃³)⁹` for
`f(y) = 𝔍(y/(1+y))`, with the two inverses moved to the left:
`(1+y) ψ(b) f = D(s̃)³ D(s̃³)⁹`. -/
theorem combQI_f_eq :
    (1 + X) * modTwoComp combI2_psi combQI_b * modTwoComp modTwoJz artTower_Phi =
      modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9 := by
  have hs0 := artTowerC4_s_constantCoeff
  have hf : modTwoComp modTwoJz artTower_Phi =
      modTwoComp modTwoEta⁻¹ artTowerC4_s ^ 6 * modTwoComp modTwoEta (artTowerC4_s ^ 3) ^ 3 *
        modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9 := by
    rw [modTwoJz, artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1 artTower_Phi_constantCoeff,
      ← artTowerC4_s, modTwoJ, combQI_comp_mul _ _ _ hs0, combQI_comp_mul _ _ _ hs0,
      combQI_comp_mul _ _ _ hs0, combQI_comp_pow _ _ hs0, combQI_comp_pow _ _ hs0,
      combQI_comp_pow _ _ hs0, combQI_comp_pow _ _ hs0, modTwoGauge_expand_comp _ _ hs0,
      modTwoGauge_expand_comp _ _ hs0]
  -- `E(s̃)³ = Ỹ`, `E(s̃³)³ = Θ(s̃³)`
  have hE1 : modTwoComp modTwoEta artTowerC4_s ^ 3 = artTowerC4_Y := by
    rw [← combQI_comp_pow _ _ hs0, modTwo_jacobi, artTowerC4_Y]
  have hE3 : modTwoComp modTwoEta (artTowerC4_s ^ 3) ^ 3 = combQI_Ya := by
    rw [← combQI_comp_pow _ _ combQI_s_cube_constantCoeff, modTwo_jacobi, combQI_Ya]
  have hEi : modTwoComp modTwoEta⁻¹ artTowerC4_s * modTwoComp modTwoEta artTowerC4_s = 1 := by
    rw [← combQI_comp_mul _ _ _ hs0, mul_comm, modTwoBridge_eta_mul_inv, combQI_comp_one _ hs0]
  have k1 : (1 + X) * modTwoComp modTwoEta (artTowerC4_s ^ 3) ^ 3 =
      modTwoComp modTwoEta artTowerC4_s ^ 9 := by
    rw [hE3, combQI_Ya_rel, ← hE1, ← pow_mul]
  have k2 : modTwoComp modTwoEta⁻¹ artTowerC4_s ^ 6 * modTwoComp modTwoEta artTowerC4_s ^ 6 =
      1 := by
    rw [← mul_pow, hEi, one_pow]
  have k3 : modTwoComp combI2_psi combQI_b * modTwoComp modTwoEta artTowerC4_s ^ 3 = 1 := by
    rw [hE1, combQI_psi_b_mul]
  rw [hf]
  linear_combination
    (modTwoComp combI2_psi combQI_b * modTwoComp modTwoEta⁻¹ artTowerC4_s ^ 6 *
      (modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9)) * k1 +
    (modTwoComp combI2_psi combQI_b * modTwoComp modTwoEta artTowerC4_s ^ 3 *
      (modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9)) * k2 +
    (modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9) * k3

/-! ## Jet fields under `f ↦ f ∘ φ` and the jet fields of `ψ ∘ a`, `ψ ∘ b` -/

/-- `Φ(a_j(f ∘ φ))`, `j < N`, lies in the field of the first `N` jets of `f`. -/
theorem combQI_PhiL_jet_comp_mem (f : (ZMod 2)⟦X⟧) (N j : ℕ) (hj : j < N) :
    artTower_PhiL (modTwoJet (modTwoComp f artTower_Phi) j) ∈ modTwoJetField f N := by
  rw [artTower_jet_comp, map_sum]
  refine sum_mem fun k hk ↦ ?_
  rw [map_mul, artTower_PhiL_invol]
  refine mul_mem ((bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ modTwoJetField f N)
    (artTower_PhiL_mem_bot (artTowerC4_jet_comp_coeff_mem j k)))
      (IntermediateField.subset_adjoin _ _ ⟨k, ?_, rfl⟩)
  have := Finset.mem_range.mp hk
  show k < N
  omega

/-- **Jet fields under the coordinate change**: `F₂(y)(a_j(f ∘ φ) : j < N)` is the image under
`Φ` of `F₂(z)(a_j(f) : j < N)`, for every power series `f` and every `N`. -/
theorem combQI_mem_jetField_comp_Phi (f : (ZMod 2)⟦X⟧) (N : ℕ) (x : Ω) :
    x ∈ modTwoJetField (modTwoComp f artTower_Phi) N ↔ artTower_PhiL x ∈ modTwoJetField f N := by
  have key : ∀ (g : (ZMod 2)⟦X⟧) (x : Ω), x ∈ modTwoJetField (modTwoComp g artTower_Phi) N →
      artTower_PhiL x ∈ modTwoJetField g N := by
    intro g x hx
    let W : IntermediateField 𝔽 Ω :=
      ((modTwoJetField g N).toSubfield.comap artTower_PhiL).toIntermediateField
        fun r ↦ ((bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ modTwoJetField g N)
          (artTower_PhiL_bot r))
    have hle : modTwoJetField (modTwoComp g artTower_Phi) N ≤ W := by
      rw [modTwoJetField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, hj, rfl⟩
      exact combQI_PhiL_jet_comp_mem g N j hj
    exact hle hx
  refine ⟨key f x, fun h ↦ ?_⟩
  have h' := key (modTwoComp f artTower_Phi) (artTower_PhiL x)
    (by rw [artTower_comp_Phi_Phi]; exact h)
  rwa [artTower_PhiL_invol] at h'

/-- Mutually inverse power series have the same jet fields (`ν(f) ν(g) = 1`). -/
theorem combQI_jetField_of_mul_eq_one {f g : (ZMod 2)⟦X⟧} (h : f * g = 1) (N : ℕ) :
    modTwoJetField f N = modTwoJetField g N := by
  have h0 : constantCoeff f * constantCoeff g = 1 := by rw [← map_mul, h, map_one]
  have hf : constantCoeff f ≠ 0 := left_ne_zero_of_mul_eq_one h0
  have hg : constantCoeff g ≠ 0 := right_ne_zero_of_mul_eq_one h0
  have hν : modTwoNormTaylor f * modTwoNormTaylor g = 1 := by
    rw [← modTwo_normTaylor_mul f g hf hg, h, modTwoGauge_normTaylor_one]
  exact le_antisymm
    (modTwoJets_jetField_le (modTwoCoeffsIn_of_mul_eq_one (modTwoJets_coeffsIn_jetField g N)
      (by rw [mul_comm]; exact hν)))
    (modTwoJets_jetField_le (modTwoCoeffsIn_of_mul_eq_one (modTwoJets_coeffsIn_jetField f N) hν))

/-- The jet fields of `ψ ∘ a` and `ψ ∘ b` coincide for every truncation order `N` (not only
dyadic ones). -/
theorem combQI_jetField_psi_a_eq_b (N : ℕ) :
    modTwoJetField (modTwoComp combI2_psi combQI_a) N =
      modTwoJetField (modTwoComp combI2_psi combQI_b) N := by
  rw [combQI_jetField_of_mul_eq_one combQI_psi_a_mul, combQI_jetField_of_mul_eq_one
    combQI_psi_b_mul, combQI_Ya_eq, artTowerC4_Y_eq]
  ext x
  rw [combQI_mem_jetField_comp_Phi, combQI_mem_jetField_comp_Phi, thetaTower_jets_ab]

/-- **`F₂(y)(a_j(ψ∘a) : j < d) = F₂(y)(a_j(ψ∘b) : j < d) = L_d`** for `d = 2ⁿ` (the display
before the proposition on the derivative fields of the reduced Ising unit). -/
theorem combQI_jetField_psi (n : ℕ) :
    modTwoJetField (modTwoComp combI2_psi combQI_a) (2 ^ n) =
        modTwoJetField (modTwoComp combI2_psi combQI_b) (2 ^ n) ∧
      modTwoJetField (modTwoComp combI2_psi combQI_b) (2 ^ n) = artTower_Ly n := by
  refine ⟨combQI_jetField_psi_a_eq_b _, ?_⟩
  rw [combQI_jetField_of_mul_eq_one combQI_psi_b_mul, artTowerC4_Y_eq]
  ext x
  rw [combQI_mem_jetField_comp_Phi, thetaTower_jets_b, artTowerC3_mem_Ly]

/-! ## Equation `eq:actualfield` -/

/-- **Equation `eq:actualfield` as one equality**: `F₂(y)(a_j(U) : j < N) = L_N = F₂(y) · K_N`,
`N = 2ⁿ`, where `K_N` is embedded by `x = b(y)`: the right-hand side is generated over `F₂(y)` by
the theta ratios `u_{l,r}(q₀(b(y))) = u_{l,r}(s̃)`, `l ≤ n`. -/
theorem combQI_Ly_eq_thetaField (n : ℕ) :
    artTower_Ly n = thetaTowerField (modTwoComp combI2_q0 combQI_b) n ∧
      artTower_Ly n = thetaTowerField artTowerC4_s n := by
  have key : artTower_Ly n = thetaTowerField artTowerC4_s n := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · let W : IntermediateField 𝔽 Ω :=
        ((thetaTowerField artTowerC4_s n).toSubfield.comap artTower_PhiL).toIntermediateField
          fun r ↦ ((bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ thetaTowerField artTowerC4_s n)
            (artTower_PhiL_bot r))
      have hle : thetaTowerField modTwoS n ≤ W := by
        rw [thetaTowerField, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, r, hr, rfl⟩
        show artTower_PhiL (thetaTowerU modTwoS l r) ∈ thetaTowerField artTowerC4_s n
        rw [← artTowerC4_U_eq]
        exact IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
      have h := hle ((artTowerC3_mem_Ly n x).mp hx)
      have h' : artTower_PhiL (artTower_PhiL x) ∈ thetaTowerField artTowerC4_s n := h
      rwa [artTower_PhiL_invol] at h'
    · rw [thetaTowerField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, hl, r, hr, rfl⟩
      rw [SetLike.mem_coe, artTowerC3_mem_Ly, artTowerC4_U_eq, artTower_PhiL_invol]
      exact IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
  exact ⟨by rw [combQI_q0_b]; exact key, key⟩

/-! ## Equations `eq:Ugauge` and `eq:trunc-gauge` -/

/-- The manuscript's `V_d(b(y))`: `V_d = thetaTowerV n ∘ q₀` as a series in `x`, and
`V_d ∘ b = thetaTowerV n ∘ s̃`. -/
theorem combQI_Vd_b (n : ℕ) :
    modTwoComp (modTwoComp (thetaTowerV n) combI2_q0) combQI_b =
      modTwoComp (thetaTowerV n) artTowerC4_s := by
  rw [artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combQI_b_constantCoeff, combQI_q0_b]

/-- The manuscript's `V_d(a(y))`: `V_d ∘ a = thetaTowerV n ∘ s̃³`. -/
theorem combQI_Vd_a (n : ℕ) :
    modTwoComp (modTwoComp (thetaTowerV n) combI2_q0) combQI_a =
      modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) := by
  rw [artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combQI_a_constantCoeff, combQI_q0_a]

/-- The exponents: `7 + 3μ_d = -(−7 + 9λ_d)` and `7 + 10μ_d = -c_d` (odd), `d = 2ⁿ`, in the
manuscript's constants `λ_d = combI_lam d`, `c_d = combI_cd d = 30λ_d - 7`. -/
theorem combQI_exponents (n : ℕ) :
    ((7 + 3 * thetaTowerMu n : ℕ) : ℚ) = -(-7 + 9 * combI_lam (2 ^ n)) ∧
      ((7 + 10 * thetaTowerMu n : ℕ) : ℚ) = -combI_cd (2 ^ n) ∧
      Odd (7 + 10 * thetaTowerMu n) := by
  obtain ⟨-, c, e, -, hc, he, hcμ, heμ⟩ := combI_gauge_cd n (2 ^ n) rfl
  refine ⟨?_, ?_, ⟨3 + 5 * thetaTowerMu n, by ring⟩⟩
  · rw [← he, heμ]
    push_cast
    ring
  · rw [← hc, hcμ]
    push_cast
    ring

/-- **The factor `A_d^* = (1+y)^{-7+9λ_d} V_d(b)³ V_d(a)⁹`** of equation `eq:trunc-gauge`
(`d = 2ⁿ`; `-7 + 9λ_d = -(7 + 3μ_d)`, `V_d(b) = thetaTowerV n ∘ s̃`,
`V_d(a) = thetaTowerV n ∘ s̃³`). -/
noncomputable def combQI_Astar (n : ℕ) : (ZMod 2)⟦X⟧ :=
  ((1 + X : (ZMod 2)⟦X⟧)⁻¹) ^ (7 + 3 * thetaTowerMu n) *
    modTwoComp (thetaTowerV n) artTowerC4_s ^ 3 *
      modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) ^ 9

/-- `A_d^* = Q₀ ∘ φ` with `Q₀ = (1+z)^{7+3μ} V(s)³ V(s³)⁹`, the unit of the `z`-coordinate gauge
relation `thetaTower_actual_gauge`. -/
theorem combQI_Astar_eq (n : ℕ) :
    combQI_Astar n = modTwoComp ((1 + X) ^ (7 + 3 * thetaTowerMu n) *
      modTwoComp (thetaTowerV n) modTwoS ^ 3 *
        modTwoComp (thetaTowerV n) (modTwoS ^ 3) ^ 9) artTower_Phi := by
  have hφ := artTower_Phi_constantCoeff
  have h1 : (1 + artTower_Phi) = (1 + X : (ZMod 2)⟦X⟧)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr combQI_one_add_Phi_mul
  rw [combQI_comp_mul _ _ _ hφ, combQI_comp_mul _ _ _ hφ, combQI_comp_pow _ _ hφ,
    combQI_comp_pow _ _ hφ, combQI_comp_pow _ _ hφ, combQI_comp_one_add_X _ hφ, h1,
    artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1 hφ,
    artTowerC4_comp_assoc _ _ _ modTwoGauge_S_cube_constantCoeff hφ, ← artTowerC4_s,
    ← combQI_s_cube_eq, combQI_Astar]

/-- `A_d^*(0) = 1`. -/
theorem combQI_Astar_constantCoeff (n : ℕ) : constantCoeff (combQI_Astar n) = 1 := by
  rw [combQI_Astar_eq, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, map_mul,
    map_mul, map_pow, map_pow, map_pow, map_add, map_one, constantCoeff_X,
    modTwoGauge_comp_constantCoeff _ _ modTwo_S_spec.2.1,
    modTwoGauge_comp_constantCoeff _ _ modTwoGauge_S_cube_constantCoeff,
    modTwoGauge_V_constantCoeff]
  norm_num

/-- **`A_d^* ∈ L_d^*`, with all its normalised Hasse derivatives**: `A_d^*` is a nonzero element
of `L_d = artTower_Ly n` and `D^{[j]} A_d^* / A_d^* ∈ L_d` for every `j`. -/
theorem combQI_Astar_mem (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_Astar n) ∈ artTower_Ly n ∧
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_Astar n) ≠ 0 ∧
      ∀ j, modTwoJet (combQI_Astar n) j ∈ artTower_Ly n := by
  obtain ⟨hV1, hV3⟩ := thetaTower_gauge_mem n
  have hQ₀mem : HahnSeries.ofPowerSeries ℤ (ZMod 2) ((1 + X) ^ (7 + 3 * thetaTowerMu n) *
      modTwoComp (thetaTowerV n) modTwoS ^ 3 *
        modTwoComp (thetaTowerV n) (modTwoS ^ 3) ^ 9) ∈ thetaTowerField modTwoS n := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_one,
      HahnSeries.ofPowerSeries_X]
    exact mul_mem (mul_mem (pow_mem (add_mem (one_mem _) (modTwoGauge_single_mem _)) _)
      (pow_mem hV1 _)) (pow_mem hV3 _)
  refine ⟨?_, modTwoGauge_coe_ne_zero (by rw [combQI_Astar_constantCoeff]; exact one_ne_zero),
    fun j ↦ ?_⟩
  · rw [combQI_Astar_eq, ← artTower_PhiL_coe]
    exact artTowerC4_PhiL_mem n hQ₀mem
  · rw [combQI_Astar_eq]
    exact artTowerC4_jet_comp_mem n _ hQ₀mem j

/-- **The gauge relation in `y` with the explicit unit `A_d^*`**:
`U = A_d^* Ỹ^{7+10μ_d} Ξ^{8d}` for a formal unit `Ξ` (`thetaTower_actual_gauge` composed with
`φ`; `Ỹ = ψ(b)⁻¹`). -/
theorem combQI_gauge_Astar (n : ℕ) :
    ∃ Ξ : (ZMod 2)⟦X⟧, constantCoeff Ξ = 1 ∧
      artTower_Uy = combQI_Astar n * artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
        Ξ ^ (8 * 2 ^ n) := by
  obtain ⟨Ξ, hΞ, hJ⟩ := thetaTower_actual_gauge n
  have hφ := artTower_Phi_constantCoeff
  refine ⟨modTwoComp Ξ artTower_Phi, ?_, ?_⟩
  · rw [modTwoGauge_comp_constantCoeff _ _ hφ, hΞ]
  · rw [artTower_Uy, hJ, combQI_comp_mul _ _ _ hφ, combQI_comp_mul _ _ _ hφ,
      combQI_comp_pow _ _ hφ, combQI_comp_pow _ _ hφ, ← combQI_Astar_eq, ← artTowerC4_Y_eq]

/-- **Equation `eq:Ugauge` in the coordinate `y`**, `d = 2ⁿ`: with the integers
`c = c_d = 30λ_d - 7` (odd) and `e = -7 + 9λ_d`, both negative, there is a formal unit `Ξ` with
`U = (1+y)^{e} ψ(b)^{c} V_d(b)³ V_d(a)⁹ Ξ^{8d}`; the two negative powers are moved to the left:
`U (1+y)^{-e} ψ(b)^{-c} = V_d(b)³ V_d(a)⁹ Ξ^{8d}`. Here `V_d` is the series
`thetaTowerV n ∘ q₀` in `x`, composed with `b` and `a`. -/
theorem combQI_Ugauge_y (n : ℕ) :
    ∃ (c e : ℤ) (Ξ : (ZMod 2)⟦X⟧), (c : ℚ) = combI_cd (2 ^ n) ∧
      (c : ℚ) = (21 + 40 * (2 ^ n : ℚ) ^ 2 - 112 * (2 ^ n : ℚ) ^ 4) / 3 ∧
      (e : ℚ) = -7 + 9 * combI_lam (2 ^ n) ∧ Odd c ∧ c < 0 ∧ e < 0 ∧ constantCoeff Ξ = 1 ∧
      artTower_Uy * (1 + X) ^ (-e).toNat * modTwoComp combI2_psi combQI_b ^ (-c).toNat =
        modTwoComp (modTwoComp (thetaTowerV n) combI2_q0) combQI_b ^ 3 *
          modTwoComp (modTwoComp (thetaTowerV n) combI2_q0) combQI_a ^ 9 * Ξ ^ (8 * 2 ^ n) := by
  obtain ⟨hcd, c, e, hodd, hc, he, hcμ, heμ⟩ := combI_gauge_cd n (2 ^ n) rfl
  obtain ⟨Ξ, hΞ, hU⟩ := combQI_gauge_Astar n
  refine ⟨c, e, Ξ, hc, by rw [hc, hcd], he, hodd, by omega, by omega, hΞ, ?_⟩
  have h1 : (-e).toNat = 7 + 3 * thetaTowerMu n := by omega
  have h2 : (-c).toNat = 7 + 10 * thetaTowerMu n := by omega
  have hinv : (1 + X : (ZMod 2)⟦X⟧)⁻¹ * (1 + X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have k1 : ((1 + X : (ZMod 2)⟦X⟧)⁻¹) ^ (7 + 3 * thetaTowerMu n) *
      (1 + X) ^ (7 + 3 * thetaTowerMu n) = 1 := by rw [← mul_pow, hinv, one_pow]
  have k2 : artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
      modTwoComp combI2_psi combQI_b ^ (7 + 10 * thetaTowerMu n) = 1 := by
    rw [← mul_pow, mul_comm, combQI_psi_b_mul, one_pow]
  rw [h1, h2, combQI_Vd_b, combQI_Vd_a, hU, combQI_Astar]
  linear_combination
    (modTwoComp (thetaTowerV n) artTowerC4_s ^ 3 *
      modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) ^ 9 * Ξ ^ (8 * 2 ^ n) *
        artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
          modTwoComp combI2_psi combQI_b ^ (7 + 10 * thetaTowerMu n)) * k1 +
    (modTwoComp (thetaTowerV n) artTowerC4_s ^ 3 *
      modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) ^ 9 * Ξ ^ (8 * 2 ^ n)) * k2

/-- **`V_1 = 1`**: the gauge series of level `d = 1` is trivial (the gauge identity
`thetaTower_gauge` at `n = 0` reads `V_1 Θ = Θ`). -/
theorem combQI_V_zero : thetaTowerV 0 = 1 := by
  have h := thetaTower_gauge 0
  have hsum := thetaTower_sum 0
  have hodd : thetaTowerOdd 0 = {1} := by decide
  have hA : thetaTowerA 0 = 0 := by decide
  have hS : thetaTowerS 0 = 1 := by decide
  rw [hodd, Finset.sum_singleton] at hsum
  rw [hodd, Finset.prod_singleton, hA, hS] at h
  norm_num at h
  have hθ : thetaTowerLevelTheta 0 ((1 : ℕ) : ℤ) = thetaTowerJacobi := hsum
  have hne : thetaTowerJacobi ≠ 0 := fun h0 ↦ by
    have := thetaTowerField_jacobi_constantCoeff
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h' : thetaTowerV 0 * thetaTowerJacobi = 1 * thetaTowerJacobi := by
    rw [one_mul]
    convert h using 2
    exact hθ.symm
  exact mul_right_cancel₀ hne h'

/-- **Equation `eq:Ugauge` for `d = 1`**: `U = (1+y)⁻¹⁰ ψ(b)⁻¹⁷ Ξ₁⁸` (with `V_1 = 1`,
`combQI_V_zero`), in the form `U (1+y)¹⁰ ψ(b)¹⁷ = Ξ₁⁸` for a formal unit `Ξ₁`. -/
theorem combQI_Ugauge_y_one :
    ∃ Ξ : (ZMod 2)⟦X⟧, constantCoeff Ξ = 1 ∧
      artTower_Uy * (1 + X) ^ 10 * modTwoComp combI2_psi combQI_b ^ 17 = Ξ ^ 8 := by
  have hμ : thetaTowerMu 0 = 1 := by decide
  obtain ⟨Ξ', hΞ', hU⟩ := combQI_gauge_Astar 0
  refine ⟨Ξ', hΞ', ?_⟩
  have hinv : (1 + X : (ZMod 2)⟦X⟧)⁻¹ * (1 + X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have k1 : ((1 + X : (ZMod 2)⟦X⟧)⁻¹) ^ 10 * (1 + X) ^ 10 = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have k2 : artTowerC4_Y ^ 17 * modTwoComp combI2_psi combQI_b ^ 17 = 1 := by
    rw [← mul_pow, mul_comm, combQI_psi_b_mul, one_pow]
  rw [hU, combQI_Astar, hμ, combQI_V_zero, combQI_comp_one _ artTowerC4_s_constantCoeff,
    combQI_comp_one _ combQI_s_cube_constantCoeff, show 7 + 3 * 1 = 10 from rfl,
    show 7 + 10 * 1 = 17 from rfl, show 8 * 2 ^ 0 = 8 from rfl, one_pow, one_pow, mul_one,
    mul_one]
  generalize (1 + X : (ZMod 2)⟦X⟧)⁻¹ ^ 10 = i at k1 ⊢
  generalize (1 + X : (ZMod 2)⟦X⟧) ^ 10 = j at k1 ⊢
  linear_combination (Ξ' ^ 8 * artTowerC4_Y ^ 17 * modTwoComp combI2_psi combQI_b ^ 17) * k1 +
    Ξ' ^ 8 * k2

/-- `ψ(b)` has nonzero constant term. -/
theorem combQI_psi_b_constantCoeff : constantCoeff (modTwoComp combI2_psi combQI_b) ≠ 0 := by
  have h0 := congrArg constantCoeff combQI_psi_b_mul
  rw [map_mul, map_one] at h0
  exact left_ne_zero_of_mul_eq_one h0

/-- `𝒯_B 𝒯_Ỹ = 1` for `B = ψ ∘ b` and `Ỹ = Θ(s̃)`, where `𝒯_h(w) = h(y+w)/h(y)`. -/
theorem combQI_nu_psi_b_mul :
    modTwoNormTaylor (modTwoComp combI2_psi combQI_b) * modTwoNormTaylor artTowerC4_Y = 1 := by
  rw [← modTwo_normTaylor_mul _ _ combQI_psi_b_constantCoeff
    (by rw [artTowerC4_Y_constantCoeff]; exact one_ne_zero), combQI_psi_b_mul,
    modTwoGauge_normTaylor_one]

/-- **The normalised gauge relation with the explicit unit `A_d^*`**:
`𝒯_U = 𝒯_{A_d^*} 𝒯_Ỹ^{7+10μ_d} 𝒯_Ξ^{8d}` with `𝒯_Ξ^{8d} ≡ 1 (mod w^{8d})`, where
`𝒯_h(w) = h(y+w)/h(y)` and `Ỹ = ψ(b)⁻¹`. -/
theorem combQI_nu_gauge_Astar (n : ℕ) :
    ∃ Ξ : (ZMod 2)⟦X⟧, constantCoeff Ξ = 1 ∧
      modTwoNormTaylor artTower_Uy = modTwoNormTaylor (combQI_Astar n) *
        modTwoNormTaylor artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
          modTwoNormTaylor Ξ ^ (8 * 2 ^ n) ∧
      (X : PowerSeries Ω) ^ (8 * 2 ^ n) ∣ modTwoNormTaylor Ξ ^ (8 * 2 ^ n) - 1 := by
  obtain ⟨Ξ, hΞ, hU⟩ := combQI_gauge_Astar n
  have hne : ∀ f : (ZMod 2)⟦X⟧, constantCoeff f = 1 → constantCoeff f ≠ 0 := fun f hf ↦ by
    rw [hf]
    exact one_ne_zero
  have hA := combQI_Astar_constantCoeff n
  have hYq : constantCoeff (artTowerC4_Y ^ (7 + 10 * thetaTowerMu n)) ≠ 0 := by
    rw [map_pow, artTowerC4_Y_constantCoeff, one_pow]
    exact one_ne_zero
  have hΞq : constantCoeff (Ξ ^ (8 * 2 ^ n)) ≠ 0 := by
    rw [map_pow, hΞ, one_pow]
    exact one_ne_zero
  have hfrob := artTowerC4_frob_dvd Ξ hΞ (n + 3)
  rw [show 2 ^ (n + 3) = 8 * 2 ^ n by ring] at hfrob
  refine ⟨Ξ, hΞ, ?_, hfrob⟩
  rw [hU, modTwo_normTaylor_mul _ _ (by rw [map_mul]; exact mul_ne_zero (hne _ hA) hYq) hΞq,
    modTwo_normTaylor_mul _ _ (hne _ hA) hYq,
    modTwoGauge_normTaylor_pow _ (hne _ artTowerC4_Y_constantCoeff),
    modTwoGauge_normTaylor_pow _ (hne _ hΞ)]

/-- **Equation `eq:trunc-gauge`** (`N = 8d`, `d = 2ⁿ`, `B = ψ ∘ b`, `𝒯_h(w) = h(y+w)/h(y)`):
`𝒯_U(w) ≡ 𝒯_{A_d^*}(w) 𝒯_B(w)^{c_d} (mod w^N)`. Since `c_d = -(7 + 10μ_d)` is negative, the
power of `𝒯_B` is moved to the left: `𝒯_U 𝒯_B^{-c_d} ≡ 𝒯_{A_d^*} (mod w^{8d})`. -/
theorem combQI_trunc_gauge (n : ℕ) :
    (X : PowerSeries Ω) ^ (8 * 2 ^ n) ∣
      modTwoNormTaylor artTower_Uy *
          modTwoNormTaylor (modTwoComp combI2_psi combQI_b) ^ (7 + 10 * thetaTowerMu n) -
        modTwoNormTaylor (combQI_Astar n) := by
  obtain ⟨Ξ, -, hνU, hfrob⟩ := combQI_nu_gauge_Astar n
  have hνB : modTwoNormTaylor artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
      modTwoNormTaylor (modTwoComp combI2_psi combQI_b) ^ (7 + 10 * thetaTowerMu n) = 1 := by
    rw [← mul_pow, mul_comm, combQI_nu_psi_b_mul, one_pow]
  have e : modTwoNormTaylor artTower_Uy *
        modTwoNormTaylor (modTwoComp combI2_psi combQI_b) ^ (7 + 10 * thetaTowerMu n) -
      modTwoNormTaylor (combQI_Astar n) =
        modTwoNormTaylor (combQI_Astar n) * (modTwoNormTaylor Ξ ^ (8 * 2 ^ n) - 1) := by
    rw [hνU]
    linear_combination (modTwoNormTaylor (combQI_Astar n) * modTwoNormTaylor Ξ ^ (8 * 2 ^ n)) *
      hνB
  rw [e]
  exact dvd_mul_of_dvd_right hfrob _

/-- **Equation `eq:trunc-gauge` as written**, with the negative power `𝒯_B^{c_d}` read as the
`|c_d|`-th power of the inverse series `𝒯_B⁻¹` in `F₂⸨y⸩⟦w⟧`:
`𝒯_U ≡ 𝒯_{A_d^*} (𝒯_B⁻¹)^{7+10μ_d} (mod w^{8d})`. -/
theorem combQI_trunc_gauge_inv (n : ℕ) :
    (X : PowerSeries Ω) ^ (8 * 2 ^ n) ∣
      modTwoNormTaylor artTower_Uy - modTwoNormTaylor (combQI_Astar n) *
        (modTwoNormTaylor (modTwoComp combI2_psi combQI_b))⁻¹ ^ (7 + 10 * thetaTowerMu n) := by
  obtain ⟨Ξ, -, hνU, hfrob⟩ := combQI_nu_gauge_Astar n
  have h0 : constantCoeff (modTwoNormTaylor (modTwoComp combI2_psi combQI_b)) ≠ 0 := by
    rw [modTwoGauge_normTaylor_constantCoeff _ combQI_psi_b_constantCoeff]
    exact one_ne_zero
  have hinv : (modTwoNormTaylor (modTwoComp combI2_psi combQI_b))⁻¹ =
      modTwoNormTaylor artTowerC4_Y :=
    (PowerSeries.inv_eq_iff_mul_eq_one h0).mpr (by rw [mul_comm]; exact combQI_nu_psi_b_mul)
  have e : modTwoNormTaylor artTower_Uy - modTwoNormTaylor (combQI_Astar n) *
        (modTwoNormTaylor (modTwoComp combI2_psi combQI_b))⁻¹ ^ (7 + 10 * thetaTowerMu n) =
      modTwoNormTaylor (combQI_Astar n) *
        modTwoNormTaylor artTowerC4_Y ^ (7 + 10 * thetaTowerMu n) *
          (modTwoNormTaylor Ξ ^ (8 * 2 ^ n) - 1) := by
    rw [hinv, hνU]
    ring
  rw [e]
  exact dvd_mul_of_dvd_right hfrob _

end Ising3D
