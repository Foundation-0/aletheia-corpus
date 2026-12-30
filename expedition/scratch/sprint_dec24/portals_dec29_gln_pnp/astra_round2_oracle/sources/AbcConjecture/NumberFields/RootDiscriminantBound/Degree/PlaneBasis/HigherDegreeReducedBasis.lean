import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.NoShortVector
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.DualShearLattice
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.ShearBasis
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.LatticeBasisPullback
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.ConstantBound

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem absNorm_dual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]

theorem six_div_mul_six_div_eq :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, absNorm_dual_one]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num

theorem exists_isPlaneBasis_of_two_le (wide : ExistsWideShear) (reduced : ReducedBasis) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), IsPlaneBasis e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ PlaneSpace F := (shear F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = shear F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → PlaneSpace F := fun i => shear F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linearIndependent_shear x hε.ne' v
  have hspan : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => shear F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (mem_span_shear_iff x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with hρ'
  have hρρ : ρ * ρ' = 36 := six_div_mul_six_div_eq
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have hρ'0 : 0 ≤ ρ' := by
    rw [hρ', absNorm_dual_one]
    push_cast
    positivity
  have hne (p : 𝓞 F × 𝓞 F) (hp : shear F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have hlat : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz hz0
    obtain ⟨p, rfl⟩ := (mem_span_shear_iff x ε v z).1 hz
    exact one_le_mul_norm_shear hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (hne p hz0)
  have hdual : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → IsDualVector (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [hspan] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := exists_norm_shear_le_of_isDualVector x hε y hy0 hy
    exact (one_le_mul_norm_shear hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle hρ'0)
  obtain ⟨b', hspan', hlen, hcoord⟩ := reduced (PlaneSpace F) _ b ρ ρ' hb hlat hdual
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := one_le_mul_norm_shear hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', he'⟩ := exists_basis_map_eq_of_span_eq ψ hinj v hb b' hspan'
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, he' k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = shear F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (norm_shear_mul_le x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, he' j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := hcoord c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK hρ0)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← hρρ]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := planeLoss_le (finrank ℚ F) hd
      simpa only [mul_assoc] using this

end AbcNumberFields.DegreeFree
