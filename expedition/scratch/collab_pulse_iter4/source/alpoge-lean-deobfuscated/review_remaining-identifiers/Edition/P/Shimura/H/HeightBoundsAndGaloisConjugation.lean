/- Reading edition
Defines a polynomial height bound for Lie data at algebraic points, derives it from two
inputs, and proves lemmas on proportional products, Galois conjugation, inert conjugacy
and weighted dehomogenization.
-/

import P.Shimura.N.NormalizedHeightsAcrossThetaLevels
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.A.AdjointRepresentationEigenvectors

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.RelationInput
open MvPolynomial PureShimura2 MixedDatum
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated formsOver)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 isInertConjugate IsInertiaOnAlgebraic specializationData4 beta2 ratios_eq_of_proportional ratios_eq_of_galois_translate)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def lieSizeHeightBound : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ (𝔥 : Siegel2.Lie (g + r)) (N : ℕ), MixedShimura2.IsAdmissibleExtension 𝔥 T ∧ 𝔥 ≤ beta2 ⊥ T ∧ MixedShimura2.SizeAtMost2 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem lieSizeHeightBound_of_first (l : MixedShimura2.auxiliaryForms) (h : MixedShimura2.Special2.UniformFrobeniusCondition) : lieSizeHeightBound := fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (MixedShimura2.Special2.normalizer_admissible_and_hull_le l MixedShimura2.Special2.isSymmSub_bot p.1).1, le_rfl, u⟩
theorem lieSizeHeightBound_of_second (l : MixedShimura2.auxiliaryForms) (h : MixedShimura2.Special2.BoundedLieHullStatement) : lieSizeHeightBound := fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (MixedShimura2.Special2.block_condition_iff_decomposition l).2 (a.2.1 A m), c⟩
  rw [MixedShimura2.specialHull, sup_eq_left.2 (show MixedShimura2.modular_uniform_below_budget g ⊥ ≤ MixedShimura2.partner T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.hMatrixInput g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem admissible_sup_and_orbit_eq (l : MixedShimura2.auxiliaryForms) {𝔲 : MixedShimura2.Sub r} (hu : MixedShimura2.Special2.depth4 𝔲) {p T : CoordinateFamily (g + r)} (pm : p ∈ MixedShimura2.siegelBlockMatrices g r) (AuxiliaryBounds : T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) p)
    {𝔥 : Siegel2.Lie (g + r)} (a1 : MixedShimura2.IsAdmissibleExtension 𝔥 T) (a2 : 𝔥 ≤ beta2 ⊥ T) :
    MixedShimura2.IsAdmissibleExtension (MixedShimura2.modular_uniform_below_budget g 𝔲 ⊔ 𝔥) T ∧ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲 ⊔ 𝔥) T = MixedShimura2.lieLocus (MixedShimura2.specialHull 𝔲 p) p := by
  have le : MixedShimura2.modular_uniform_below_budget g ⊥ ≤ MixedShimura2.modular_uniform_below_budget g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, hUProp, -⟩ := MixedShimura2.Special2.sup_admissible_and_rank_increase l hu (a1.left_combined_of_linear_input l) ((MixedShimura2.locus_mono a2 T).trans ((MixedShimura2.Special2.normalizer_orbit_subset_hull_orbit l MixedShimura2.Special2.isSymmSub_bot AuxiliaryBounds.1).trans
    (MixedShimura2.locus_mono (sup_le_sup_left le _) T)))
  rw [← MixedShimura2.Special2.hull_orbit_eq_of_mem l hu pm AuxiliaryBounds]
  exact ⟨a1.up le_sup_right u1.2.1, hUProp.antisymm (MixedShimura2.locus_mono (sup_le ((((l.hMatrixInput g r).2.2 T AuxiliaryBounds.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem proportional_product2 {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : NonzeroScalarProportional a a') (h' : NonzeroScalarProportional b b') :
    NonzeroScalarProportional (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem proportional_galois_product (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : NonzeroScalarProportional (fun i => σ (a i)) a') (h' : NonzeroScalarProportional (fun i => σ (b i)) b') :
    NonzeroScalarProportional (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using proportional_product2 h h'
theorem roots_of_product_factors {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (coordinateRatio (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (coordinateRatio a i)) ∧ ∀ i, P (coordinateRatio b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem inertConj_comp {ξ baseHom2 : κ → ℂ} {O : ValuationSubring ℂ} (h : isInertConjugate ξ baseHom2 O) (e : κ' → κ) : isInertConjugate (ξ ∘ e) (baseHom2 ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem inertConj_symm {ξ baseHom2 : κ → ℂ} {O : ValuationSubring ℂ} (h : isInertConjugate ξ baseHom2 O) : isInertConjugate baseHom2 ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have hConjAl := Siegel2.ValuationGaloisDescent.isAlgebraic_ringHom_apply (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at hConjAl
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b hConjAl (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ hConjAl.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem exists_conjugate_field_bounded (σ : ℂ ≃+* ℂ) {K k k₃ : ComplexSubfield} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : ComplexSubfield) (_ : NumberField k') (_ : NumberField (k ⊔ k' : ComplexSubfield)),
      logRootDiscriminant2 k' = logRootDiscriminant2 k ∧ (finrank ℚ (k ⊔ k' : ComplexSubfield) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [logRootDiscriminant2, logRootDiscriminant2, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem degree_bound_of_ratios_mem_number_field (k : ComplexSubfield) [NumberField k] {x : κ → ℂ} (h : ∀ i, coordinateRatio x i ∈ k) : Siegel2.F.BoundedAlgebraicDegree ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem exists_homogeneous_lift2 [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (coordinateRatio y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← MixedShimura2.toFiltration_smul2 h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, coordinateRatio, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem eval2 [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : ComplexSubfield} {V}
    (h : Siegel2.F.Closed2 (X ×ˢ X') (formsOver (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (coordinateRatio (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, hTMem, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => exists_homogeneous_lift2 (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := hTMem hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem card_image_le_of_large_finset {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (hTwoLe19 : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ coordinateRatio (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans hTwoLe19)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f hAtZero3 f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 hAtZero3) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', ratios_eq_of_proportional e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem height_le_of_coupled_bounds {h h' R β U P : ℝ} (h0 : 0 ≤ h') (hRPos6 : 0 ≤ R) (hBetaNonneg6 : 0 ≤ β) (hUNonneg6 : 0 ≤ U) (hMulBound6 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (e3 : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u hMulBound6
  have hMulPMono : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U hUNonneg6]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (hMulPMono (by linarith))
  have a3 := e3.trans (hMulPMono (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [hMulPMono a2, hMulPMono s0, hMulPMono (hMulPMono s0)]))
  linarith [hMulPMono s0, hMulPMono (hMulPMono s0), hMulPMono (hMulPMono (hMulPMono s0))]
theorem le_mul_of_coupled_linear_bounds {h h' hM R s σ δ n C BoundedFrobeniusPrime heightCoeff2 modCoeff logTerm5 auxConst4 errorTerm22 lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (hRPos6 : 0 ≤ R) (n0 : 0 ≤ n)
    (hDeltaPos14 : 1 ≤ δ) (relativeMass : 0 ≤ errorTerm22) (l1 : 0 ≤ lL) (a0 : 0 ≤ auxConst4) (hYNonneg7 : 0 ≤ Y) (hSLeDelta2 : s ≤ δ) (MatrixSubspaceSizeProperties : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |BoundedFrobeniusPrime| + |heightCoeff2| + |modCoeff| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ logTerm5 * δ ^ 2 + (s * errorTerm22 + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ heightCoeff2 * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (hHMLe : hM ≤ modCoeff * (h' + 1))
    (e3 : h ≤ BoundedFrobeniusPrime * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (auxConst4 + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|logTerm5| + errorTerm22 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + auxConst4 + |modCoeff|) + 2) * Z := by
  have hAbsNonnegA := abs_nonneg BoundedFrobeniusPrime
  have hAbsNonnegB := abs_nonneg heightCoeff2
  have hAbsNonnegC := abs_nonneg modCoeff
  have hScaleNonneg : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have hMulBound6 : 1 ≤ P := by linarith
  have hDeltaLeZ : δ ≤ Z := by nlinarith
  have hBetaNonneg6 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self logTerm5) MatrixSubspaceSizeProperties (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (hSLeDelta2.trans hDeltaLeZ) relativeMass
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have hMulLe : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hYLeWZ : Y ≤ W * Z := (le_mul_of_one_le_left hYNonneg7 hDeltaPos14).trans ZY
  have hMulLeN := mul_le_mul_of_nonneg_left hYLeWZ n0
  have a7 := hHMLe.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have hProdNonneg : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) hBetaNonneg6
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) hBetaNonneg6
  have hMulAbsLe := mul_le_mul_of_nonneg_right (show |modCoeff| ≤ P by linarith) h1
  have hMulNonneg := mul_nonneg n0 hYNonneg7
  have hUBound := u _ (abs_nonneg logTerm5)
  have hAbsCompat := abs_nonneg logTerm5
  have := height_le_of_coupled_bounds (U := (|logTerm5| + errorTerm22 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + auxConst4 + |modCoeff|) * Z) h1 hRPos6 hBetaNonneg6
    (by linarith [u _ relativeMass, u _ a0, u _ hAbsNonnegC]) hMulBound6 e (by linarith [u _ a0, u _ hAbsNonnegC])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ relativeMass, u _ a0, u _ hAbsNonnegC]) (by positivity) (by linarith)))
    (e3.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ relativeMass, u _ a0, u _ hAbsNonnegC]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left hDeltaLeZ n0]
end MixedShimura3.RelationInput
