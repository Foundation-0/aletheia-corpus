import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree
import Ising.PaperII.Results.Arithmetic.CyclicTrace
import Ising.Shared.MagneticField.Isotropic.Geometry
import Ising.Shared.MagneticField.Isotropic.Coefficients
import Ising.Shared.MagneticField.Isotropic.AnSum
import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Arithmetic.CyclotomicNorms.Fixed
import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclo

/-!
# Paper II, revision 84385d0: new results (cube_droplets, fixed_field_fixed_y, cyclic_norm_product)

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

open Ising3D

/-- In direction `-e` a finite set has as many exits as in direction `e`. -/
theorem chR84D_aux_card_exits_neg (e : CubicSite) (T : Finset CubicSite) :
    (T.filter fun v ↦ v - e ∉ T).card = (lowTG_exits e T).card := by
  set U := T.image (· - e) with hU
  have hmem : ∀ v, v ∈ U ↔ v + e ∈ T := by
    intro v
    simp only [hU, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨v + e, h, by simp⟩
  have hex : lowTG_exits e T = T \ U := by
    ext v
    simp only [lowTG_exits, Finset.mem_filter, Finset.mem_sdiff, hmem]
  have hcard : U.card = T.card :=
    Finset.card_image_of_injective _ fun a b h ↦ by simpa using h
  have himg : (T.filter fun v ↦ v - e ∉ T) = (U \ T).image (· + e) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, hmem]
    constructor
    · rintro ⟨hw, hwe⟩
      exact ⟨w - e, ⟨by simpa using hw, hwe⟩, by simp⟩
    · rintro ⟨v, ⟨hv, hvn⟩, rfl⟩
      exact ⟨hv, by simpa using hvn⟩
  rw [himg, Finset.card_image_of_injective _ (add_left_injective e), hex,
    Finset.card_sdiff_comm hcard]

/-- The challenge's boundary count is twice the library's `isoFld_half`. -/
theorem chR84D_aux_boundaryBonds_eq (S : Finset CubicSite) :
    boundaryBonds S = 2 * isoFld_half S := by
  have hdir : ∀ p : Fin 3 × Bool, (S.filter fun x ↦ cubicNbr x p ∉ S).card =
      (lowTG_exits (unitVec p.1) S).card := by
    rintro ⟨d, b⟩
    cases b
    · exact chR84D_aux_card_exits_neg _ S
    · rfl
  have hswap : boundaryBonds S =
      ∑ p : Fin 3 × Bool, (S.filter fun x ↦ cubicNbr x p ∉ S).card := by
    simp only [boundaryBonds, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl fun p _ ↦ hdir p, isoFldG_half_eq_exits]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  ring

/-- The challenge's cube is the library's `lowT_cube`. -/
theorem chR84D_aux_cubeSet_eq (ℓ : ℕ) : cubeSet ℓ = lowT_cube ℓ := rfl

/-- The coefficients of `newtonSum L m` for `L > 2m` in terms of the free energy. -/
theorem chR84D_aux_newtonSum_coeff (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL : 2 * m < L)
    (s : ℕ) :
    (newtonSum L m).coeff s =
      -((m : ℚ) * MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy) := by
  rw [ch_aux_newtonSum_eq m hm L hL, exAE_q_map, AddMonoidAlgebra.coeff_smul_apply,
    isoFldS_fieldCoeff_coeff, smul_eq_mul, neg_mul]

/-- **C90 (cubes are the optimal droplets).** (01:342-349 of 7431775a) "Among finite sets of
reversed spins in `ℤ³` with `6ℓ²` boundary bonds, a cube attains the largest possible volume, `ℓ³`";
the degree law `[y^s t^m] f ≠ 0 ⇒ 27 m² ≤ s³` (`f = -Σ G_m t^m/m`); and "the coefficient of `y^{3ℓ²}
t^{ℓ³}` in `V⁻¹ log Q_V` has a strictly positive limit as `V → ∞`" (that coefficient is `-[y^{3ℓ²}]
newtonSum_L(ℓ³)/ℓ³`). This is `lem:magnetic-degree`, which the challenge leaves out as a step of
proof. -/
theorem cube_droplets :
    (∀ (S : Finset CubicSite) (ℓ : ℕ), boundaryBonds S = 6 * ℓ ^ 2 → S.card ≤ ℓ ^ 3) ∧
    (∀ ℓ : ℕ, boundaryBonds (cubeSet ℓ) = 6 * ℓ ^ 2 ∧ (cubeSet ℓ).card = ℓ ^ 3) ∧
    (∀ m s : ℕ, 1 ≤ m → (G m).coeff s ≠ 0 → 27 * m ^ 2 ≤ s ^ 3) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℚ, 0 < c ∧
      Tendsto (fun L : ℕ ↦ -((newtonSum (L + 1) (ℓ ^ 3)).coeff (3 * ℓ ^ 2)) / ((ℓ : ℚ) ^ 3))
        atTop (𝓝 c) := by
  refine ⟨fun S ℓ hS ↦ ?_, fun ℓ ↦ ?_, fun m s hm hs ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [chR84D_aux_boundaryBonds_eq] at hS
    have h1 := isoFld_card_sq_le S
    have h2 : isoFld_half S = 3 * ℓ ^ 2 := by omega
    rw [h2] at h1
    have h3 : S.card ^ 2 ≤ (ℓ ^ 3) ^ 2 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3
  · rw [chR84D_aux_boundaryBonds_eq, chR84D_aux_cubeSet_eq, isoFld_cube_half, isoFld_cube_card]
    exact ⟨by ring, rfl⟩
  · rw [G, chR84D_aux_newtonSum_coeff m hm (2 * m + 1) (by omega)] at hs
    have hne : MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy ≠ 0 := fun h ↦ hs (by simp [h])
    exact (isoFld_coeff_law.1 m s hne).2
  · have hpos : 1 ≤ ℓ ^ 3 := Nat.one_le_pow _ _ hℓ
    refine ⟨MvPowerSeries.coeff (lowT_mono (ℓ ^ 3) (3 * ℓ ^ 2)) isoFld_freeEnergy,
      lt_of_lt_of_le one_pos (isoFld_coeff_law.2 ℓ hℓ), tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    refine ⟨2 * ℓ ^ 3, fun L hL ↦ ?_⟩
    have hℓ0 : (ℓ : ℚ) ^ 3 ≠ 0 := by positivity
    rw [chR84D_aux_newtonSum_coeff (ℓ ^ 3) hpos (L + 1) (by omega), neg_neg, Nat.cast_pow,
      mul_div_cancel_left₀ _ hℓ0]

set_option linter.unusedVariables false in
/-- **C91 (the fixed field at a fixed temperature).** (01:139-141 of 7431775a) "At fixed `0 < y < 1`
every rational function of `t` invariant under spin reversal is a rational function of `ξ`." (C5 is
stated with `y` indeterminate.) -/
theorem fixed_field_fixed_y (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ σ : RatFn ℂ ≃ₐ[ℂ] RatFn ℂ, σ (ratVar ℂ) = (ratVar ℂ)⁻¹ ∧
      IntermediateField.fixedField (Subgroup.zpowers σ) =
        IntermediateField.adjoin ℂ
          {algebraMap ℂ (RatFn ℂ) ((1 - y : ℝ) : ℂ) * ratVar ℂ / (1 + ratVar ℂ) ^ 2} := by
  set c : ℂ := ((1 - y : ℝ) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, Complex.ofReal_ne_zero]
    linarith
  let ψ : RatFn ℂ ≃+* RatFunc ℂ := (FractionRing.algEquiv ℂ[X] (RatFunc ℂ)).toRingEquiv
  have hψC : ∀ a : ℂ, ψ (algebraMap ℂ (RatFn ℂ) a) = algebraMap ℂ (RatFunc ℂ) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFn ℂ),
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]
    exact AlgEquiv.commutes _ _
  let σ : RatFn ℂ ≃ₐ[ℂ] RatFn ℂ :=
    AlgEquiv.ofCommutes (ψ.trans ((p2B_sigma ℂ).toRingEquiv.trans ψ.symm)) fun a ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hψC, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.commutes, RingEquiv.symm_apply_eq, hψC]
  have hσ : ∀ x, ψ (σ x) = p2B_sigma ℂ (ψ x) := fun x ↦ by simp [σ]
  have hX : ψ (ratVar ℂ) = RatFunc.X := by
    change FractionRing.algEquiv ℂ[X] (RatFunc ℂ) (ratVar ℂ) = RatFunc.X
    rw [ratVar, AlgEquiv.commutes, RatFunc.algebraMap_X]
  have hxi : ψ (algebraMap ℂ (RatFn ℂ) c * ratVar ℂ / (1 + ratVar ℂ) ^ 2) = p2B_xi c := by
    rw [map_div₀, map_mul, map_pow, map_add, map_one, hψC, hX, p2B_xi, p2B_s,
      RatFunc.algebraMap_eq_C, mul_div_assoc]
  refine ⟨σ, ψ.injective ?_, ?_⟩
  · rw [hσ, hX, p2B_sigma_X, map_inv₀, hX]
  · ext x
    rw [IntermediateField.mem_fixedField_iff,
      chB_aux_mem_adjoin_iff (RingEquiv.refl ℂ) ψ (fun a ↦ hψC a), Set.image_singleton, hxi,
      ← p2B_sigma_eq_self_iff c hc, ← hσ, ψ.injective.eq_iff]
    constructor
    · intro h
      exact h _ (Subgroup.mem_zpowers _)
    · intro h g hg
      have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (RatFn ℂ ≃ₐ[ℂ] RatFn ℂ) x := by
        rw [Subgroup.zpowers_le]
        exact h
      exact hle hg

/-- **C92 (eq:intro-norm of 84385d0).** (eq:intro-norm; eq:allroots of section 3) In any extension
`M` of `E(t)` containing a primitive `m`-th root of unity, `𝒞_m[Q_V] = ∏_{j<m} Q_V(ζ_m^j t, y)`;
with C2 and the definition of `newtonSum` this gives `G_m = -V⁻¹ [t^m] ∏_{j<m} Q_V(ζ_m^j t, y)` for
`L > 2m` (C3). -/
theorem cyclic_norm_product (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (M : Type) [Field M]
    [Algebra (RatFn Ey) M] (ζ : M) (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (RatFn Ey) M (cycNorm (QE L) m) =
      ∏ j ∈ Finset.range m, evalRot (QE L) (ζ ^ j) := by
  let _ : Algebra (RatFunc (RatFunc ℚ)) M :=
    ((algebraMap (RatFn Ey) M).comp chB_aux_Phi.symm.toRingHom).toAlgebra
  have h := p2B_cyclo_paper_allroots ((QE L).map (chB_aux_psi : Ey →+* RatFunc ℚ)) m hm hζ
  have hx : algebraMap (RatFunc (RatFunc ℚ)) M (chB_aux_Phi (cycNorm (QE L) m)) =
      algebraMap (RatFn Ey) M (cycNorm (QE L) m) := by
    simp [RingHom.algebraMap_toAlgebra]
  rw [← chB_aux_Phi_cycNorm, hx] at h
  rw [h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [evalRot, p2B_evalRot, eval₂_map]
  congr 1
  · refine RingHom.ext fun c ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.algebraMap_toAlgebra,
      RingHom.coe_coe]
    congr 1
    exact (RingEquiv.symm_apply_eq _).2 (chB_aux_Phi_C c).symm
  · simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply]
    congr 2
    rw [← chB_aux_Phi_t]
    exact chB_aux_Phi.symm_apply_apply tE

end IsingGalois
