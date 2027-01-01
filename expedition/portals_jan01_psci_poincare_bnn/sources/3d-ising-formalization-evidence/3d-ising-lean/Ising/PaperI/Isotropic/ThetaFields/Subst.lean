import Ising.Shared.Foundations.CollectedResults

/-!
# The theta tower over `𝔽₂(x)`: the substitution `x ↦ β(z)`

The theta field `K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`) lives in `F₂((x))`, the library's
theta field `L_n = thetaTowerField modTwoS n` in `F₂((z))`; the second is the base change of the
first along `x = β(z) = z/(1+z)⁴`. This file builds the substitution homomorphism
`Ψ : F₂((x)) → F₂((z))`, `f(x) ↦ f(β(z))` (`combR_thetaX_Psi`), and shows:

* `s = q₀ ∘ β` (`combR_thetaX_q0_beta`), hence `Ψ(u_{l,r}(q₀)) = u_{l,r}(s)` (`combR_thetaX_Psi_U`);
* `Ψ(x) = β` and `Ψ(F₂(x)) ⊆ F` for every subfield `F ∋ β` (`combR_thetaX_Psi_alg_mem`);
* `Ψ(K_d) ⊆ L_n` (`combR_thetaX_Psi_mem`);
* the theta elements `u_{n,r}(q₀)`, `r` an odd representative, are pairwise distinct
  (`combR_thetaX_U_inj`), and lie in `K_d` for every integer index (`combR_thetaX_U_mem`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- `β(z) = Δ(s(z))` as a power series in `z` (it is `z/(1+z)⁴`, `thetaTowerField_delta`). -/
noncomputable def combR_thetaX_beta : (ZMod 2)⟦X⟧ := modTwoComp combI2_Delta modTwoS

/-- `β(0) = 0`. -/
theorem combR_thetaX_beta_cc : constantCoeff combR_thetaX_beta = 0 := by
  rw [combR_thetaX_beta, modTwoGauge_comp_constantCoeff _ _ modTwo_S_spec.2.1]
  exact combI2_Delta_constantCoeff

/-- The power series `β(z)` is the rational function `β = z/(1+z)⁴`. -/
theorem combR_thetaX_beta_coe :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) combR_thetaX_beta = algebraMap 𝔽 Ω modTwoBeta :=
  thetaTowerField_delta

/-- `β ≠ 0`. -/
theorem combR_thetaX_beta_ne_zero : combR_thetaX_beta ≠ 0 := by
  intro h
  apply artTowerC3_beta_ne_zero
  rw [← combR_thetaX_beta_coe, h, map_zero]

/-- Substitution of a nonzero power series without constant term is injective. -/
theorem combR_thetaX_subst_injective (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (hg0 : g ≠ 0) : Function.Injective (modTwoSubstHom g hg) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hd : constantCoeff (divXPowOrder f) ≠ 0 := fun h ↦
    hf0 (constantCoeff_divXPowOrder_eq_zero_iff.mp h)
  have e := congrArg (modTwoSubstHom g hg) (X_pow_order_mul_divXPowOrder (f := f))
  rw [hf, map_mul, map_pow, modTwoSubstHom_X] at e
  have h2 : modTwoSubstHom g hg (divXPowOrder f) ≠ 0 := by
    intro h0
    apply hd
    have h3 := modTwoGauge_comp_constantCoeff (divXPowOrder f) g hg
    rw [modTwoComp, ← modTwoSubstHom_apply g hg, h0, map_zero] at h3
    exact h3.symm
  exact mul_ne_zero (pow_ne_zero _ hg0) h2 e

/-- The substitution `f(x) ↦ f(β(z))` from `F₂⟦x⟧` to `F₂((z))`. -/
noncomputable def combR_thetaX_PsiG : (ZMod 2)⟦X⟧ →+* Ω :=
  (HahnSeries.ofPowerSeries ℤ (ZMod 2)).comp
    (modTwoSubstHom combR_thetaX_beta combR_thetaX_beta_cc)

/-- The substitution `f(x) ↦ f(β(z))` is injective. -/
theorem combR_thetaX_PsiG_injective : Function.Injective combR_thetaX_PsiG :=
  HahnSeries.ofPowerSeries_injective.comp
    (combR_thetaX_subst_injective _ _ combR_thetaX_beta_ne_zero)

/-- **The substitution `Ψ : F₂((x)) → F₂((z))`**, `Ψ(f) = f ∘ β`. -/
noncomputable def combR_thetaX_Psi : Ω →+* Ω :=
  IsFractionRing.lift (A := (ZMod 2)⟦X⟧) combR_thetaX_PsiG_injective

/-- `Ψ` on power series is the substitution `f ↦ f ∘ β`. -/
theorem combR_thetaX_Psi_coe (f : (ZMod 2)⟦X⟧) :
    combR_thetaX_Psi (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f combR_thetaX_beta) := by
  have h := IsFractionRing.lift_algebraMap (K := Ω) combR_thetaX_PsiG_injective f
  rw [LaurentSeries.coe_algebraMap] at h
  rw [combR_thetaX_Psi, h, combR_thetaX_PsiG, RingHom.comp_apply, modTwoSubstHom_apply]
  rfl

/-- `Ψ` is injective. -/
theorem combR_thetaX_Psi_injective : Function.Injective combR_thetaX_Psi :=
  combR_thetaX_Psi.injective

/-- **`s = q₀ ∘ β`**: both have `Δ`-image `β`, and `q₀ ∘ Δ = x`. -/
theorem combR_thetaX_q0_beta : modTwoComp combI2_q0 combR_thetaX_beta = modTwoS := by
  have hu : IsUnit (coeff 1 combI2_Delta) := by
    rw [combI2_Delta_coeff_one]
    exact isUnit_one
  have hS : combI2_q0 = combI2_Delta.substInvOfIsUnit hu := by
    rw [combI2_q0]
    simp only [hu, ↓reduceDIte]
  have hL : modTwoComp combI2_q0 combI2_Delta = X := by
    rw [hS, modTwoComp]
    exact subst_substInvOfIsUnit_left combI2_Delta combI2_Delta_constantCoeff hu
  rw [combR_thetaX_beta, ← artTowerC4_comp_assoc _ _ _ combI2_Delta_constantCoeff
    modTwo_S_spec.2.1, hL, modTwoComp]
  exact subst_X (HasSubst.of_constantCoeff_zero' modTwo_S_spec.2.1)

/-- **`Ψ(u_{l,r}(q₀)) = u_{l,r}(s)`.** -/
theorem combR_thetaX_Psi_U (l : ℕ) (r : ℤ) :
    combR_thetaX_Psi (thetaTowerU combI2_q0 l r) = thetaTowerU modTwoS l r := by
  rw [thetaTowerU, thetaTowerU, map_div₀, combR_thetaX_Psi_coe, combR_thetaX_Psi_coe,
    artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combR_thetaX_beta_cc,
    artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combR_thetaX_beta_cc, combR_thetaX_q0_beta]

/-- `Ψ(x) = β`. -/
theorem combR_thetaX_Psi_x : combR_thetaX_Psi combI2_x = algebraMap 𝔽 Ω modTwoBeta := by
  rw [← combI2_x_coe, combR_thetaX_Psi_coe, modTwoComp,
    subst_X (HasSubst.of_constantCoeff_zero' combR_thetaX_beta_cc), combR_thetaX_beta_coe]

/-- `Ψ` maps `F₂(x)` into every subfield containing `β`. -/
theorem combR_thetaX_Psi_alg_mem (S : Subfield Ω) (hS : algebraMap 𝔽 Ω modTwoBeta ∈ S)
    (r : 𝔽) : combR_thetaX_Psi (algebraMap 𝔽 Ω r) ∈ S := by
  refine modTwo_algebraMap_mem_subfield (S.comap combR_thetaX_Psi) ?_ r
  show combR_thetaX_Psi (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ∈ S
  rw [← combI2_x_eq, combR_thetaX_Psi_x]
  exact hS

/-- `Ψ` maps `F₂(x)` into `F₂(z)`. -/
theorem combR_thetaX_Psi_alg (r : 𝔽) : ∃ r' : 𝔽,
    combR_thetaX_Psi (algebraMap 𝔽 Ω r) = algebraMap 𝔽 Ω r' := by
  have h := combR_thetaX_Psi_alg_mem (⊥ : IntermediateField 𝔽 Ω).toSubfield
    (IntermediateField.algebraMap_mem _ _) r
  obtain ⟨r', hr'⟩ := IntermediateField.mem_bot.mp h
  exact ⟨r', hr'.symm⟩

/-- **`Ψ(K_d) ⊆ L_n`.** -/
theorem combR_thetaX_Psi_mem (n : ℕ) {k : Ω} (hk : k ∈ thetaTowerField combI2_q0 n) :
    combR_thetaX_Psi k ∈ thetaTowerField modTwoS n := by
  let W : IntermediateField 𝔽 Ω :=
    ((thetaTowerField modTwoS n).toSubfield.comap combR_thetaX_Psi).toIntermediateField
      fun r ↦ Subfield.mem_comap.mpr (combR_thetaX_Psi_alg_mem
        (thetaTowerField modTwoS n).toSubfield (IntermediateField.algebraMap_mem _ _) r)
  have hle : thetaTowerField combI2_q0 n ≤ W := by
    rw [thetaTowerField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, hl, r, hr, rfl⟩
    show combR_thetaX_Psi _ ∈ thetaTowerField modTwoS n
    rw [combR_thetaX_Psi_U]
    exact IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
  exact hle hk

/-- Theta elements of level `l` and any integer index lie in `K_{2^l}`. -/
theorem combR_thetaX_U_mem (l : ℕ) (r : ℤ) :
    thetaTowerU combI2_q0 l r ∈ thetaTowerField combI2_q0 l := by
  rcases Int.even_or_odd r with he | ho
  · rw [combG_U_even combI2_q0 combI2_q0_spec.1 l he]
    exact zero_mem _
  · exact combI2_U_mem_K l ho

/-- The theta elements of the odd representatives of a level are pairwise distinct. -/
theorem combR_thetaX_U_inj (n : ℕ) {c c' : ℕ} (hc : c ∈ thetaTowerOdd n)
    (hc' : c' ∈ thetaTowerOdd n)
    (h : thetaTowerU combI2_q0 n c = thetaTowerU combI2_q0 n c') : c = c' := by
  refine artTowerC4I_U_inj n hc hc' ?_
  rw [artTowerC4_U_eq, artTowerC4_U_eq, ← combR_thetaX_Psi_U, ← combR_thetaX_Psi_U, h]

end Ising3D
