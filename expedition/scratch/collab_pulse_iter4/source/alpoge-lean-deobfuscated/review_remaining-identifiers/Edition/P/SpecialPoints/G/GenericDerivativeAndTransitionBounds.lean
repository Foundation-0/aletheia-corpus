/- Reading edition
Combines evaluation and coordinate extension hypotheses to bound generic derivatives,
describe loci of simultaneous function values and control coefficients of row transitions.
-/

import P.SpecialPoints.G.GenericValueArithmeticAndRowChanges

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.C.GenericValueBounds
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight
open MatrixGroup (AuxiliaryBounds AlgNumbers)
open M (hCrossIntegral FrobeniusNorm AlgRelTransitivity)
variable {F : ℕ → ℕ} {T : AuxiliaryBounds} {ξ x : T.X}
theorem val_of_cleared_denominator {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, hab, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.fixedPoints ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.indicatorWeight g).coeff d) = T.ι ((T.indicatorWeight h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.indicatorWeight r).coeff (d + j))) (show g * A = h * B from iota_injective (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, AuxiliaryBounds.torusCoaction_homogeneous a, AuxiliaryBounds.torusCoaction_homogeneous b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ iota_injective).2 fun z => hab (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((AuxiliaryBounds.torusCoaction_eval g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, AuxiliaryBounds.coeff_torusCoaction_homogeneous h d, AuxiliaryBounds.coeff_torusCoaction_homogeneous g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (iota_injective (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : MonotoneWithAckermannLowerBound F) (r1 : AlgRelTransitivity F)
include g r1

theorem generic_derivative_bound_of_inputs (va : DiscreteValueAndLogHeightBounds) (hModel19 : M.existsWeightZeroQuotient F) : genericDerivativeBound (hxPolar F) := by
  intro T m R m0 ξ ε gp n a i f hNeZero57 h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := exists_fraction_field_evaluation gp
  have : levelPowerOperator (scaleOfGrowthBound g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, firstRadius ℂ ((scaleOfGrowthBound g m0.1).affineLineGrading 10) (hCrossIntegral m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact value_bound_div (s := scaleOfGrowthBound g m0.1) r1 (value_bound_coordinate _) (value_bound_coordinate _)
  have v0 : T.detPowerForm a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ iota_injective).2 fun z => hNeZero57 (by rw [z, mul_zero, map_zero])))
  have v1 : T.detPowerForm (Function.update a.t i f) = T.detPowerForm a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [AuxiliaryBounds.detPowerForm, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := hModel19 T m _ (frobenius_norm_mono m0 ((scaleOfGrowthBound g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (algebraic_over_coords_pi fun b => algebraic_over_coords_prod2 (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ algebraic_over_coords_mono2 h ((scaleOfGrowthBound g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact algebraic_over_coords_mono2 (value_bound_of_pow (s := scaleOfGrowthBound g m0.1) (k := 11) r1 T.kpos (algebraic_over_coords_mono2 this ((scaleOfGrowthBound g m0.1).succ_of_scale_by_q 10).ge)) ((scaleOfGrowthBound g m0.1).up (j := 99))

theorem bounded_generic_value_locus_of_inputs (en : M.BoundedIntegralProps F) (compatibleVectors : M.IntegralEvaluationRangeCoefficientBound F) : boundedGenericValueLocus (hxPolar F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := exists_fraction_field_evaluation gp
  replace h : ∀ i, firstRadius ℂ R (hCrossIntegral m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u hStep16 using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : levelPowerOperator (scaleOfGrowthBound g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, hStep16]
  have t : ∀ i, firstRadius ℂ ((scaleOfGrowthBound g m0.1).affineLineGrading 9) (hCrossIntegral m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => algebraic_over_coords_mono2 (bounded_dependence_of_quotient m0.1 m0.2.1
    (P := map (algebraMap AlgNumbers ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.height_bound_map _ ((p1 i).2 α)⟩ (boundedPoly_C (of_int_cast_abs_le (Int.ofNat_le.2 (K.P.eq_zero_of_zsmul_eq_zero m0.1 (k := 1))) (K.P.eq_zero_of_zsmul_eq_zero m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (aLeM g (n := 9) (by omega) R)
  have G := compatibleVectors T m _ (frobenius_norm_mono m0 ((scaleOfGrowthBound g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (le_affineLineGrading_of_le _ _ _) fun i =>
    representation_bound_mono ((en T m _ (frobenius_norm_mono m0 ((scaleOfGrowthBound g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact algebraic_over_coords_mono2 (t i) (scaleOfGrowthBound g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact value_bound_mul (s := scaleOfGrowthBound g m0.1) r1 (algebraic_over_coords_mono2 (h i) ((scaleOfGrowthBound g m0.1).up (i := 0))) (t i))) ((scaleOfGrowthBound g m0.1).succ_of_scale_by_q 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, coeffBound2 (F ((scaleOfGrowthBound g m0.1).affineLineGrading 11)) S ∧ ∀ w, S w ↔ ∃ x, (hCrossIntegral m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := everyAtom.complex_equivalence_extension.scaleOfGrowthBound g m0.1
    have := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g m0.1) (K.P.predicate_bound_mono G ((scaleOfGrowthBound g m0.1).succ_of_scale_by_q 11).ge)).comp
    exact predicate_bound_at_level (scaleOfGrowthBound g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => val_of_cleared_denominator (gp.2 _) (hStep16 i) (k i).1 (k i).2⟩

theorem ackermannBound2 (va : DiscreteValueAndLogHeightBounds) (en : M.BoundedIntegralProps F) (gatherAt : genericDerivativeBound F) : boundedRowTransition (hxPolar F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π hPull h hp hCompat hNeZero57 _
  obtain ⟨e, he, hε⟩ := exists_fraction_field_evaluation gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have hPsiComm : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := hPull.pull γ π₀ p; (k f).trans (automorphism_unique_of_compatible q hp _)
  choose r hr using fun i => surjective_of_translation_hom va p (a.t i)
  obtain ⟨s, sF, hRLe, a2, hTopEq⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.affineLineGrading k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.affineLineGrading 99 = hxPolar F R :=
    ⟨scaleOfGrowthBound g m0.1, rfl, fun _ => (scaleOfGrowthBound g m0.1).up (i := 0), aLeM g (n := 1) (by omega), rfl⟩
  subst sF
  have : levelPowerOperator s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (hRLe 0)⟩
  have : levelPowerOperator s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (hRLe 0))⟩
  have hPsiD : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (isUnit_det_group_matrix γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, hPsiComm, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (isUnit_det_group_matrix γ) hp).δ j (c.t i) := fun i j => by
    rw [hPsiComm, ((h j).2.2 _).2, ← conjDerivation_apply2, ← hPsiComm, hr, (h i).1]; rfl
  have d : ∀ k i f, firstRadius ℂ (s.affineLineGrading k) (hCrossIntegral m ξ) (ε f) → firstRadius ℂ (s.affineLineGrading (k + 1)) (hCrossIntegral m ξ) (ε (a.d i f)) := fun k i f q =>
    s.succ_of_scale_by_q k ▸ gatherAt T m _ (frobenius_norm_mono m0 (hRLe k)) ξ ε gp n a i f hNeZero57 q
  have hBoundD : ∀ b i, firstRadius ℂ (s.affineLineGrading 12) (hCrossIntegral m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => algebraic_over_coords_mono2 (((en T m _ (frobenius_norm_mono m0 (hRLe 9)) _).2 (representation_bound_mono (hCompat j) (hRLe 9))).1 ξ) (s.succ_of_scale_by_q 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, ext_iota, ext_iota, map_div₀, he, he]
    exact value_bound_div r1 (z _) (z _))
  have hBoundR : ∀ i j, firstRadius ℂ (s.affineLineGrading 14) (hCrossIntegral m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => value_bound_right_inverse_entry r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) hBoundD (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, hPsiD, hY, mul_comm (c.δ _ _), ← derivation_expand_in_frame c, matrixSubring2.FiniteCoords.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have hSupportMem : ∀ (a : complementDigitSum m n) x, a.Support2 x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := hPull.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.Support2 x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [hPsiComm, o.eqv]; exact ((hp _).2 _ ((hPull.co n a).choose_spec.2 x q).1).1
  have hMemR : ∀ x, a.Support2 x → a'.Support2 (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((hSupportMem a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (hSupportMem a x q i).1)))
  choose κ k1_2 k2 using fun u : LatticeExpression n => hAckNonneg c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) hPsiD hY
    (fun k f => firstRadius ℂ (s.affineLineGrading (2 * k + 14)) (hCrossIntegral m ξ) (ε f) ∧ ∀ x, a.Support2 x → a'.Support2 (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨value_bound_zero (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨algebraic_over_coords_mono2 (hBoundD b i) s.up, fun x q q' => (hSupportMem a x q i).2 _ ((pm x q _).2 (hSupportMem a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨algebraic_over_coords_mono2 v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨value_bound_dot_product r1 (fun i => algebraic_over_coords_mono2 (hBoundR i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (hMemR x q q' i j)
        ((hSupportMem a x q i).2 f (w x q q'))⟩, fun i => ⟨value_bound_mul r1 (algebraic_over_coords_mono2 (hBoundR i j) s.up) (algebraic_over_coords_mono2 v s.up), fun x q q' =>
          mul_mem (hMemR x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, algebraic_over_coords_pi fun u => algebraic_over_coords_pi fun v => algebraic_over_coords_mono2 (k1_2 u v).1 (s.up.trans_eq hTopEq), fun x q q' u v => ⟨_, (hPull.val x _ _).2 ⟨(k1_2 u v).2 x q q', rfl⟩⟩,
    fun u => (pull_row_eq c' _ hp _ _).symm.trans (k2 u)⟩

end PureShimuraBounds2.C.GenericValueBounds
