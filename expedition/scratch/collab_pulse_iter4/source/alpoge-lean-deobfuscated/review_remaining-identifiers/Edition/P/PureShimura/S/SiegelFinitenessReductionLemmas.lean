/- Reading edition
Collects Cauchy–Schwarz estimates for the Hodge form, integral spanning vectors,
centralizer invariance of the involution and compact reduction constants, then assembles
local finiteness and translate lifting.
-/

import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.A.ArithmeticQuotientAxiomChain

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace PrimeFiltrationFamily
open PureShimura2.L
variable {n : ℕ} {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ}

theorem finite_bounded_int_matrices {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem mem_of_forall_int_mem {W : RationalSubspace n} (h : ∀ a, matrixCentralizer a ∈ W) (a : Vec2 n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [matrixCentralizer, Pi.single_apply]
theorem find (smul_of_isIntegral : QuadraticProjectionBound) : F.FiniteCompatibleSubspacesAtLevel := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := smul_of_isIntegral D P c c0
  refine ((finite_bounded_int_matrices (C * N ^ 2)).image fun v : SquareMatrix D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := mem_of_forall_int_mem (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← int_cast_mulVec_rat]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := trace_form_nondegenerate o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := mem_of_forall_int_mem (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (killingMatrix2 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [int_cast_mulVec_rat] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem posDef_cauchy_schwarz {Q : SquareMatrix n ℝ} (h : Q.PosDef) (u v : Vec2 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem killing_sq_le_hodge_product (h : x ∈ D.X) (u v : Vec2 D.n ℝ) :
    (u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.twistedKillingForm x *ᵥ u) * (v ⬝ᵥ D.twistedKillingForm x *ᵥ v) := by
  have := posDef_cauchy_schwarz (twisted_killing_posDef h) u (twistMatrix D.L x *ᵥ v)
  rwa [twisted_killing_pairing_eq u (_ *ᵥ v), twisted_killing_pairing_eq (_ *ᵥ v), mulVec_mulVec v (twistMatrix D.L x), involution_mul_self (mem_period_points_of_mem_domain h).1, one_mulVec, neg_sq,
    killing_symm (_ *ᵥ v), ← twisted_killing_pairing_eq v] at this
def frameZeroSet (a : Vec2 n ℤ) : Vec2 n ℝ := countable_algebraicClosure_rat (matrixCentralizer a)
theorem frameZeroSet_intMulVec (γ : IntGL n) (a : Vec2 n ℤ) : frameZeroSet (γ.1 *ᵥ a) = hgZero2 ℝ γ *ᵥ frameZeroSet a := by
  funext i; simp [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct]
theorem pow_bound_le_counting_bound (s2 : Siegel2.WeightedMaximum) (P : IntGL D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.IntegralChangeOfBasis P c x →
    ∀ (ι : Type) (b : ι → Vec2 D.n ℤ), (∀ l, frameZeroSet (b l) ⬝ᵥ D.twistedKillingForm x *ᵥ frameZeroSet (b l) ≤ ν) →
      (∀ l, twistMatrix D.L x *ᵥ frameZeroSet (b l) ∈ Submodule.span ℝ (Set.range fun l => frameZeroSet (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : hgZero2 ℝ P *ᵥ frameZeroSet (P⁻¹.1 *ᵥ b l) = frameZeroSet (b l) := by rw [frameZeroSet_intMulVec, mulVec_mulVec, (cast_integral_matrix_inv_products P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((hgZero2 ℝ P)ᵀ * D.twistedKillingForm x * hgZero2 ℝ P) *ᵥ v = (hgZero2 ℝ P *ᵥ u) ⬝ᵥ D.twistedKillingForm x *ᵥ hgZero2 ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (frameZeroSet (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : frameZeroSet (Pi.single i 1 : Vec2 D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, twisted_killing_pairing_eq, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (killingMatrix2 D.L ℝ) (hgZero2 ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := killing_sq_le_hodge_product hx (hgZero2 ℝ P *ᵥ Pi.single i 1) (frameZeroSet (b m))
    have a1 : c * ((hgZero2 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.twistedKillingForm x *ᵥ hgZero2 ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (twisted_killing_posDef hx).posSemidef.dotProduct_mulVec_nonneg (hgZero2 ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (hgZero2 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ b m, by
        rw [← s1, ← frameZeroSet_intMulVec]; simp [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have hZSqLtOne : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer] using this)
theorem exists_int_spanning_vectors (V : RationalSubspace n) : ∃ (s : ℕ) (z : Fin s → Vec2 n ℤ), (∀ i, matrixCentralizer (z i) ∈ V) ∧
    project2 V ≤ Submodule.span ℝ (Set.range fun i => frameZeroSet (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, matrixCentralizer (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [matrixCentralizer] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [frameZeroSet, e, countable_algebraicClosure_rat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem ad_mulVec_eq_zero_of_mem_reduce {a z : Vec2 D.n ℝ} (ha : a ∈ project2 U) (hz : z ∈ project2 (D.lieCenter U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [ad_mul_vec_antisymm, neg_eq_zero]
  refine map_real_span_mem (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, ad_mul_vec_antisymm, neg_eq_zero]
  refine map_real_span_mem (ad D.L ℝ (countable_algebraicClosure_rat b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, ad_rat_cast_real, ← rat_cast_mulVec_real, this]
  funext i; simp [countable_algebraicClosure_rat]
theorem involution_eq_on_centralizer (o : D.TorsionMatrixCompatibility (D.lieCenter U) y) (h : x - y ∈ project2 U) {z : Vec2 D.n ℝ} (hz : z ∈ project2 (D.lieCenter U)) :
    twistMatrix D.L x *ᵥ z = twistMatrix D.L y *ᵥ z := by
  have e : ∀ z ∈ project2 (D.lieCenter U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub]; exact ad_mulVec_eq_zero_of_mem_reduce h hz
  simp only [twistMatrix, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (ad_mulVec_mem_real_span o hz)]

theorem finiteTranslatesMeetingReducedSet_of_inputs (s2 : Siegel2.WeightedMaximum) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fd : F.FiniteCompatibleSubspacesAtLevel) : F.FiniteTranslatesMeetingReducedSet := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, hPairCondition, -⟩ := overflow_le_bucket_capacity D U y o
  obtain ⟨s, z, hFamilyMem, sp⟩ := exists_int_spanning_vectors (D.lieCenter U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := pow_bound_le_counting_bound s2 P c0 (ν := ∑ i, |frameZeroSet (z i) ⬝ᵥ D.twistedKillingForm y *ᵥ frameZeroSet (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → Vec2 D.n ℤ) => D.subspaceSlice U' (∑ i, r i • frameZeroSet (P.1 *ᵥ w i)))
    (finite_bounded_int_matrices B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, hActionCondition⟩
  have hm : harm D.L (hgZero2 ℝ γ) := cast_matrix_intertwines_ad h
  have hActionMulVecEq : ∀ i, twistMatrix D.L (act2 γ x) *ᵥ frameZeroSet (γ.1 *ᵥ z i) = hgZero2 ℝ γ *ᵥ twistMatrix D.L y *ᵥ frameZeroSet (z i) := fun i => by
    rw [frameZeroSet_intMulVec, show act2 γ x = hgZero2 ℝ γ *ᵥ x from rfl, hm.twistMatrix (cast_integral_matrix_inv_products γ).1, mulVec_mulVec, mul_assoc, (cast_integral_matrix_inv_products γ).2, mul_one,
      ← mulVec_mulVec, frameZeroSet, involution_eq_on_centralizer hPairCondition hx.2 (mem_real_span_iff_rho_add_central (hFamilyMem i))]
  refine ⟨_, ⟨projection_level_map_aut h d, _, hActionCondition, (translateWitt lv map_arithmeticAction2 h ((energyBounds D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ hActionCondition _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [twisted_killing_pairing_eq, hActionMulVecEq, frameZeroSet_intMulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (hgZero2 ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (hgZero2 ℝ γ), cast_matrix_preserves_killing h, ← twisted_killing_pairing_eq]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |frameZeroSet (z i) ⬝ᵥ D.twistedKillingForm y *ᵥ frameZeroSet (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [hActionMulVecEq]
    refine (Submodule.span_le (p := Submodule.comap (hgZero2 ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => frameZeroSet (γ.1 *ᵥ z l))))).2 ?_ (sp (involution_mulVec_mem_real_span hPairCondition (mem_real_span_iff_rho_add_central (hFamilyMem i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, frameZeroSet_intMulVec _ _⟩
  · rw [(translateWitt lv map_arithmeticAction2 h o).2.1]
    refine (lie_domain_eq_of_admissible ?_).symm
    have : ∑ i, r i • frameZeroSet (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = hgZero2 ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, frameZeroSet_intMulVec, mulVec_smul]
    rw [this, mulVec_sub, show act2 γ y = hgZero2 ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact arithmetic_action_mem_mapped_span ha

theorem exists_reduction_const_of_compact {K : Set (Vec2 D.n ℝ)} (kX : K ⊆ D.X) (hcAux7 : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.IntegralChangeOfBasis 1 c x := by
  have hAdContinuous : Continuous fun x : Vec2 D.n ℝ => ad D.L ℝ x := (adLinear D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.twistedKillingForm := (continuous_const.mul (continuous_const.add ((hAdContinuous.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (hcAux7.prod (isCompact_sphere (0 : Vec2 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.twistedKillingForm p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (twisted_killing_posDef (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := hcAux7.exists_bound_of_continuousOn (f := fun x i j => D.twistedKillingForm x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : IntGL D.n).1.map (Int.cast : ℤ → ℝ) = 1 from cast_integral_matrix_one, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (twisted_killing_posDef (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.twistedKillingForm x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.twistedKillingForm x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem cast_val_of_dvd (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (o : D.TorsionMatrixCompatibility U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.translatesMeeting (D.subspaceSlice U y) K).Finite) {U' : RationalSubspace D.n} (o' : D.TorsionMatrixCompatibility U' x) {O : Set (Vec2 D.n ℝ)}
    (op : IsOpen O) (hxO : x ∈ O) (p : IntGL D.n → Prop) (a : ∀ γ, p γ → IsAut2 D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.subspaceSlice U' x, ∃ γ, p γ ∧ v ∈ act2 γ '' D.subspaceSlice U y) : ∃ γ, p γ ∧ D.subspaceSlice U' x ⊆ act2 γ '' D.subspaceSlice U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (energyBounds D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨hxO, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = act2 γ '' D.subspaceSlice U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (translateWitt lv map_arithmeticAction2 (a γ b) o).1, (translateWitt lv map_arithmeticAction2 (a γ b) o).2.1⟩) fun v hWitness => by
      obtain ⟨γ, b, c⟩ := h v ⟨hWitness.1.1, hWitness.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall hWitness.1.2, hWitness.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem local_finiteness_of_translates2 (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) : F.LocalFinitenessAndTranslateLifting := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.translatesMeeting (D.subspaceSlice U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := exists_reduction_const_of_compact a b
    (periodLinearMap D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => cast_val_of_dvd lv energyBounds map_arithmeticAction2 ch o f o' isOpen_univ trivial (· ∈ D.level2 M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v hWitness => let ⟨γ, a, w, b, e⟩ := s hWitness.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem generalPosition_of_inputs (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) : F.GeneralPositionDensity := by
  rintro D U y O o op ⟨x, hxO, hx⟩
  by_contra ne
  have hGammaCondition : ∀ γ ∈ D.level2 3, IsAut2 D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (energyBounds D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := cast_val_of_dvd lv energyBounds map_arithmeticAction2 ch o (fieldInput2 D U y o).1 o' op hxO
    (fun γ => γ ∈ D.level2 3 ∧ act2 γ '' D.subspaceSlice U y ≠ D.subspaceSlice U y) (fun γ h => hGammaCondition γ h.1) fun v hWitness => by
      rw [lie_domain_eq_of_admissible hx.2] at hWitness
      by_contra z
      refine ne ⟨v, hWitness.1, hWitness.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← arithmeticAction_mul_apply, mul_inv_cancel, arithmeticAction_one_apply, Set.image_id']
      · rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]
  obtain ⟨t1, t2, hTranslateCondition⟩ := translateWitt lv map_arithmeticAction2 (hGammaCondition γ a) o
  rw [t2] at b c
  have m := c (mem_own_lie_domain hx.1)
  obtain ⟨hLeftCondition, e2⟩ := (energyBounds D _ _ t1).1 x m
  rw [← lie_domain_eq_of_admissible m.2] at b c
  exact b ((((energyBounds D U x o').2.1 _ hLeftCondition c).2 (by rw [e2, hTranslateCondition, em])).symm.trans (lie_domain_eq_of_admissible hx.2))
end PrimeFiltrationFamily

end PureShimura2
