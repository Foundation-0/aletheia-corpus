/- Reading edition
Derives restricted volume estimates and combines local defect inequalities over primes to
bound restricted volumes and degrees under joins and meets.
-/

module

public import P.Auxiliary.S.ShearDiagonalVolumeEstimates
public import P.Auxiliary.R.RelativeRankModularIdentity

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem generated_inf_comap (h₀ : A.Generated S₀) (hU : A.Generated U) : A.Generated (S₀ ⊓ U.comap2 t) :=
  generated_inf h₀ (generated_comap t hU)
theorem map_inf_comap_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.comap2 t).map t = U := by
  rw [map_inf_comap, ht, top_inf_eq]
theorem restrictedHeight_block_error_le (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Generated U)
    {q : ℚ} (hq : 0 < q)
    (hn : entriesBoundedBy t q) : |d.restrictedVolume S₀ t U - (d.rationalVolume S₀ t - d.rationalVolume (blockSum2 S₀ U) (fromCols t (q • 1)) +
      FiniteRankModel.size2 U * Real.log q)| ≤ 3 * sizeLogCost (2 * Fintype.card ι + 1) := by
  classical
  unfold DegreeTheory.restrictedVolume
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := blockSum2 S₀ U ⊓ SubmoduleModel.Sub.comap2 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have hInfComapGenerated := generated_inf_comap (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.comap2 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [map_smul_of_isUnit hc.isUnit, map_inf_comap_eq ht]
  have ker : ∀ x ∈ K.1, act2 A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [arithmeticAction_fromCols, arithmeticAction_smul_apply] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ mem_top2 _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, mem_bot2.2 (by simp [arithmeticAction_fromCols, arithmeticAction_smul_apply, e])⟩,
        by simp [arithmeticAction_fromCols]⟩
  have m₁ := degree_le_of_unit_shear d hInfComapGenerated (generated_inf_kernel (generated_direct_sum h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using entriesBoundedBy_one k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero]
      exact ⟨hx.1.1, mem_comap2.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => mem_bot2.2 (by
      simp only [arithmeticAction_sub_apply, arithmeticAction_mul_apply, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero, zero_add, arithmeticAction_smul_apply]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := degree_le_of_unit_shear d (generated_inf_kernel (generated_direct_sum h₀ hU) _) hInfComapGenerated (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using entriesBoundedBy_one k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticAction_fromRows, arithmeticAction_one_apply, arithmeticAction_smul_apply]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, mem_comap2.2 (mem_bot2.2 ?_)⟩
      rw [arithmeticAction_fromCols, arithmeticAction_smul_apply, arithmeticAction_one_apply]
      change act2 A.M.W t x + q • ((-q⁻¹) • act2 A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => mem_bot2.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have hLogInvEstimate := d.rationalVolume_smul hInfComapGenerated t hc
  rw [map_inf_comap_eq ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at hLogInvEstimate
  have := d.rationalVolume_fromCols_of_map_le h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := sizeLogCost_nonneg (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem height_le_restrictedHeight_of_factor (h₀ : A.Generated S₀) (hS' : A.Generated S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : entriesBoundedBy g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - q • (t * g)) ⊥) :
    d.rationalVolume S' t' ≤ d.restrictedVolume S₀ t (S'.map t') + FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  unfold DegreeTheory.restrictedVolume
  set V : A.M.Sub Unit := S'.map t'
  have hInfComapGenerated : A.Generated (S₀ ⊓ V.comap2 t) := generated_inf_comap h₀ (generated_map t' hS')
  have e : ∀ b ∈ S'.1, act2 A.M.W t' b = q • act2 A.M.W t (act2 A.M.W g b) := fun b hb => by
    have := mem_bot2.1 (mem_comap2.1 (h₂ hb))
    rwa [arithmeticAction_sub_apply, arithmeticAction_smul_apply, arithmeticAction_mul_apply, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.comap2 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, mem_comap2.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ SubmoduleModel.Sub.comap2 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.comap2 t).map (q • t) := by
    rw [map_smul_of_isUnit hq.isUnit, map_inf_comap]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • act2 A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := degree_le_of_unit_shear d hInfComapGenerated hS' hg h₁' h₂' h₃
  rw [d.rationalVolume_smul hInfComapGenerated t hq, ← map_smul_of_isUnit hq.isUnit, ← h₃] at m
  linarith [sizeLogCost_nonneg (Fintype.card ι + Fintype.card ι')]

theorem localTau_add_eq_rel_lift_sup [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localMapDefect ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 X X') =
      (A.pl ℓ).T.rel (A.placeImage ℓ (X ⊔ X')) (A.placeImage ℓ X ⊔ A.placeImage ℓ X') := by
  have hc : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [intMatrixCast, Matrix.one_apply]
  unfold localMapDefect
  rw [hc, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, A.blockSum3, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2,
    SubmoduleModel.Sub.map_one2]
private theorem add_le_of_rearranged_sums {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem localDefect_submodular [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : mapIntMatrix s (X ⊓ X') = mapIntMatrix s X ⊓ mapIntMatrix s X') :
    A.localMapDefect ℓ s X + A.localMapDefect ℓ s X' +
        A.localMapDefect ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (blockSum2 (mapIntMatrix s X) (mapIntMatrix s X')) ≤
      A.localMapDefect ℓ s (X ⊔ X') + A.localMapDefect ℓ s (X ⊓ X') +
        A.localMapDefect ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 X X') := by
  rw [localTau_add_eq_rel_lift_sup, localTau_add_eq_rel_lift_sup]
  unfold localMapDefect
  have hA := A.map_frobenius_lift2 ℓ s X
  have hB := A.map_frobenius_lift2 ℓ s X'
  have htop : SubmoduleModel.Sub.map (intMatrixCast ℚ s) (X ⊔ X') = mapIntMatrix s X ⊔ mapIntMatrix s X' := SubmoduleModel.Sub.map_sup2 _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (map_mono2 s ((A.placeImage ℓ).monotone.le_map_sup X X'))
    (A.map_frobenius_lift2 ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.rel_map_le s (A.placeImage ℓ (X ⊔ X')) (A.placeImage ℓ X ⊔ A.placeImage ℓ X')
  rw [htop] at e₂
  rw [SubmoduleModel.Sub.map_sup2 s (A.placeImage ℓ X)] at e₂ e₃
  rw [htop]
  refine add_le_of_rearranged_sums ((A.pl ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.placeImage ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show SubmoduleModel.Sub.map (intMatrixCast ℚ s) (X ⊓ X') = _ from h, lift_inf2]
  exact (A.pl ℓ).T.rel_anti_right _ (le_inf (map_mono2 s ((A.placeImage ℓ).monotone inf_le_left))
    (map_mono2 s ((A.placeImage ℓ).monotone inf_le_right)))
include d in
theorem tau_submodular [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.Generated X)
    (hX' : A.Generated X') (h : mapIntMatrix s (X ⊓ X') = mapIntMatrix s X ⊓ mapIntMatrix s X') :
    A.tau2 s X + A.tau2 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ (mapIntMatrix s X) (mapIntMatrix s X') ≤
      A.tau2 s (X ⊔ X') + A.tau2 s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (generated_direct_sum (generated_map (intMatrixCast ℚ s) hX) (generated_map (intMatrixCast ℚ s) hX'))
  have n₄ := d.summable s _ (generated_sup hX hX')
  have hSummableS := d.summable s _ (generated_inf hX hX')
  have hSummableIdentityCols := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (generated_direct_sum hX hX')
  simp only [joinDefect_eq_localDefect]
  unfold ArithmeticModel.tau2
  refine hasSum_le (fun ℓ => ?_)
    (((summable_log_mul_localDefect n₁).hasSum.add (summable_log_mul_localDefect n₂).hasSum).add (summable_log_mul_localDefect n₃).hasSum)
    (((summable_log_mul_localDefect n₄).hasSum.add (summable_log_mul_localDefect hSummableS).hasSum).add (summable_log_mul_localDefect hSummableIdentityCols).hasSum)
  have r := ENNReal.toReal_mono (by simp [extendedLocalDefect_ne_top, n₄, hSummableS, hSummableIdentityCols]) (localDefect_submodular ℓ s h)
  simp [ENNReal.toReal_add, extendedLocalDefect_ne_top, n₁, n₂, n₃, n₄, hSummableS, hSummableIdentityCols] at r
  simp only [localDefect_eq_toReal]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem map_clearDenominators (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : mapIntMatrix (clearDenominators t) X = X.map t := by
  have h : (denominatorProduct t : ℚ) ≠ 0 := by exact_mod_cast (denominatorProduct_pos t).ne'
  rw [mapIntMatrix, intMatrixCast_clearDenominators, map_smul_of_isUnit h.isUnit]
theorem restrictedVolume_add_deg_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.restrictedVolume S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap2 t) - d.deg (S₀ ⊓ SubmoduleModel.Sub.comap2 t ⊥) +
      A.tau2 (clearDenominators t) (S₀ ⊓ U.comap2 t) - FiniteRankModel.size2 U * Real.log (denominatorProduct t) := by
  have h : (denominatorProduct t : ℚ) ≠ 0 := by exact_mod_cast (denominatorProduct_pos t).ne'
  have hInfComapEq : infKer (clearDenominators t) (S₀ ⊓ U.comap2 t) = S₀ ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
    rw [infKer, intMatrixCast_clearDenominators, comap_smul_of_isUnit h.isUnit, inf_assoc, ← comap_inf2,
      inf_eq_right.2 bot_le]
  unfold DegreeTheory.restrictedVolume DegreeTheory.rationalVolume DegreeTheory.volume3
  rw [hInfComapEq, map_clearDenominators, map_inf_comap_eq ht]
  ring
theorem restrictedHeight_deg_sup_inf_bound (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.Generated U) (hU' : A.Generated U') :
    (d.restrictedVolume S₀ t U + d.deg U) + (d.restrictedVolume S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' - 4 * Fintype.card ι ≤
      (d.restrictedVolume S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.restrictedVolume S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have hGeneratedInfComapU := generated_inf_comap (t := t) h₀ hU
  have hGeneratedInfComapUAlt := generated_inf_comap (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').comap2 t = (S₀ ⊓ U.comap2 t) ⊔ (S₀ ⊓ U'.comap2 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (comap_mono2 _ le_sup_left))
        (inf_le_inf_left _ (comap_mono2 _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, hMapYEqU⟩ : u ∈ (S₀.map t).1 := ht ▸ mem_top2 u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine mem_comap2.2 ?_
      rw [hMapYEqU]; exact hu
    · refine mem_comap2.2 ?_
      rw [map_sub, hMapYEqU, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').comap2 t = (S₀ ⊓ U.comap2 t) ⊓ (S₀ ⊓ U'.comap2 t) := by
    rw [comap_inf2, inf_inf_distrib_left]
  have iX : ∀ V, mapIntMatrix (clearDenominators t) (S₀ ⊓ V.comap2 t) = V := fun V => by rw [map_clearDenominators, map_inf_comap_eq ht]
  have tm := tau_submodular d (clearDenominators t) hGeneratedInfComapU hGeneratedInfComapUAlt (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.sup_left hGeneratedInfComapU hGeneratedInfComapUAlt
  have size2 := congrArg (· * Real.log (denominatorProduct t)) (FiniteRankModel.dim_sup_add_dim_inf U U')
  simp only [restrictedVolume_add_deg_eq d ht, hsup, hinf]
  nlinarith
end DegreeEstimates2
end AuxiliaryTheory
