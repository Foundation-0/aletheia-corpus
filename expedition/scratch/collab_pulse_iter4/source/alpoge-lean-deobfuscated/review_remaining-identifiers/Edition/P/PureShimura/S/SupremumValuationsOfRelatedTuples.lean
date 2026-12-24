/- Reading edition
Bounds the supremum of valuations of one tuple by another when weighted products satisfy
nonzero relations, records scaling of suprema, and transports valuations along field
automorphisms of ℂ.
-/

import P.PureShimura.V.ValuationRatiosOnChartDomains
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.centralizerSet
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology
open Transfer4 (RulePiece digitIndex)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open W (IsBoundedAlgebraic ExplicitAbc AdmissibleExtension IntegralBoundedRelation)
open AlgebraicIdempotentExists.Q (le_of_mem_set valuation_le_sup_pow le_finrank_mul_of_valuation_le)
variable {D : Datum2} {p N : ℕ} {α : SquareMatrix D.n ℚ}

theorem valuation_sup_pow_le_of_relation (v : RulePiece p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, IntegralBoundedRelation X B w' (fun y => d * a y i ^ w) b) (w0 : 0 < w) (hWidthBound : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow w0.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow hWidthBound.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact valuation_le_sup_pow v (le_of_mem_set (h i) m) z
theorem sup_valuation_smul2 (v : RulePiece p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem height_bound_and_den_dvd (h : IsBoundedIsogeny D D N α) : AdmissibleExtension D D α N ((killingMatrix2 D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (mem_all_valuation_iff_integral.2 (absoluteHeight_iff.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (hom_of_projective_height h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, admissible_mul_inv h, one_mulVec]⟩⟩, d⟩
theorem scale2 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem exists_twist_by_automorphism (v : RulePiece p) (σ : ℂ ≃+* ℂ) : ∃ v' : RulePiece p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.add7 _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem main_of_inputs6 (aut : Siegel2.F.domainAutomorphismProperties) (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (seq2 : AlgebraicIdempotentExists.thetaComparisonOfDegreeBounds) :
    AuxiliarySchemeReduction := fun S exceptionRateNNReal nm' fn cr hCut D hD hLast => by
  have cs := cr D hD hLast
  obtain ⟨c, r, z, exceptionRateNNReal⟩ := exceptionRateNNReal D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, chartData2⟩ := cs
  have hQuarter := (height_bound_and_den_dvd (admissible_one2 (D := D) (Nat.succ_pos ((killingMatrix2 D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, hW0⟩, -, t⟩ := exceptionRateNNReal D 1 _ 3 chartData2.cut.chartData2.1 le_rfl hQuarter three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', w0, hWidthBound, -, t⟩ := t D 1 3 chartData2.cut.chartData2.1 hQuarter three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, hRhoNeZero, d0, hTraceLift, u1, hLeMul⟩ := seq2 D _ _ w₀ _ _ (curve_valuation_ratio_cases idealUnit frameworkInput inertia_of_inputs _) em hW0
  replace hW0 := hW0.1
  clear em exceptionRateNNReal
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, hZetaProp, hTopGram⟩ := trace_mul_neg cn fn nm' (homogeneousCoefficients_component wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [hZetaProp.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, homogeneousCoefficients_component wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have hThreeLeP : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := scale2 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((killingMatrix2 D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((killingMatrix2 D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((killingMatrix2 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have hOneLePow : 1 ≤ ((j * p + 2 : ℝ) + ((killingMatrix2 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.CramerKernelSpan.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 hOneLePow
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := le_finrank_mul_of_valuation_le aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', hvExt⟩ := exists_twist_by_automorphism v σ
  obtain ⟨α, a, hAlpha⟩ := hTopGram σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := hAlpha y m
  obtain ⟨x', q', e'⟩ := hAlpha y' m'
  obtain ⟨J, hJ, t1, t2⟩ := t α (height_bound_and_den_dvd a).1 (height_bound_and_den_dvd a).2
  obtain ⟨A, hA⟩ := rowSchedule (v := v') cn sl hCut wt a
  have hNuPow : ∀ x ∈ D.X, digitIndex C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have one_le_I_two := valuation_sup_pow_le_of_relation v' u1 hTraceLift hW0 q
    have alpha_add_three_le_two_pow_I_two := valuation_sup_pow_le_of_relation v' hLeMul hW0 hTraceLift q
    rw [valuation_eq_one3 v' d0 (by omega), one_mul, sup_valuation_smul2] at one_le_I_two alpha_add_three_le_two_pow_I_two
    exact alpha_add_three_le_two_pow_I_two.antisymm one_le_I_two
  have o : (v'.ν d ^ k') ^ 2 * translationRatio C k α x v' ^ (w₀ * w) ≤ translationRatio C k α x' v' ^ (w₀ * w) := sq_mul_le_of_two_sided_bound (C := C) (v := v') hBridge3
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.idx5 (ratMatrixToComplex α) y ^ (k * (w₀ * w)))) ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).smul_mem ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).mul_mem
      ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem hJ _) ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _).1 _)) _) (R := fun y => translationRatio C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := coord_ratio_pos (C := C) (k := k) (v := v') cn a m
      have one_le_I_two := valuation_sup_pow_le_of_relation v' t1 w0 hWidthBound m
      have alpha_add_three_le_two_pow_I_two := valuation_sup_pow_le_of_relation v' t2 hWidthBound w0 m
      rw [sup_valuation_smul2] at one_le_I_two alpha_add_three_le_two_pow_I_two
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have hSupNonneg := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.reindexRat α y) i)
      have hRhoPos := v'.ν.pos hRhoNeZero
      have hMPos := v'.ν.pos (factor_ne_zero_and_cocycle cn a m).1
      have hNuBound := (pos_valuation (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.idx5 (ratMatrixToComplex α) y ^ (k * (w₀ * w)))) * translationRatio C k α y v' ^ (w₀ * w) *
          digitIndex C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.reindexRat α y) i)) ^ w) ^ k' := by
        rw [translationRatio, div_pow, pow_mul (digitIndex C v' (translateWitt α y)), show digitIndex C v' (translateWitt α y) ^ w₀ = _ from hNuPow (W.reindexRat α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (digitIndex C v' y) w₀ w', hNuPow y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) one_le_I_two k') (pow_pos hRhoPos (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) alpha_add_three_le_two_pow_I_two k') (pow_pos hRhoPos (k' * w')).le using 1; ring) q q'
  have r1 := translationRatio_le_of_valuation_eq (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [hvExt, ← e, σ.apply_symm_apply]
  have r2 := translationRatio_le_of_valuation_eq (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [hvExt, ← e', σ.apply_symm_apply]
  have hEst := coord_ratio_pos (C := C) (k := k) (v := v') cn a q'
  have hOneLeProd : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans hThreeLeP) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (hvExt d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left hOneLePow (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans hOneLePow)]
  have hOneLePowP := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at hOneLeProd hOneLePowP ⊢
  have fin : translationRatio C k α x v' ≤ P * translationRatio C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos hW0 w0).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (coord_ratio_pos cn a q) _).le hOneLeProd).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ hOneLePowP (mul_pos hW0 w0).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (coord_ratio_pos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans hOneLePowP))
  rwa [translationRatio, translationRatio, ← mul_div_assoc, div_le_div_iff₀ (factorial_mul_prod_pos cn h m) (factorial_mul_prod_pos cn h m'), mul_assoc P] at this

end PureShimura2.TangentSymplecticCorrespondence.centralizerSet
