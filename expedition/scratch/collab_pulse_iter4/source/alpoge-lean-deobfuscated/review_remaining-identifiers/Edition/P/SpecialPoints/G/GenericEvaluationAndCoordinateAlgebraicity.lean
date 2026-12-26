/- Reading edition
Shows that generic polynomial relations hold throughout the coordinate image and derives
algebraicity over selected coordinates under a nonvanishing Jacobian condition.
-/

import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.A.AlgebraicRelationsAndPowerSeriesJets
import P.SpecialPoints.V.VanishingIdealGeneratorBounds

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.M.AlgebraicRelationsAndJets
open MvPolynomial Matrix K K.P AlgebraicHeight PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.DerivationTools
open scoped PureShimura2.MatrixGroup.importedConstantZero
variable {T : AuxiliaryBounds} {m : T.termModel} {ξ : T.X} {F : ℕ → ℕ}
theorem aeval_coordinates_eq_eval_aeval (x : T.X) (P : MvPolynomial m.κ AlgNumbers) : aeval (hCrossIntegral m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ _).symm
theorem spec (h : GeneralPosition2 ξ) (w) (u : w ∈ Set.range (hCrossIntegral m)) (P : MvPolynomial m.κ AlgNumbers) (z : aeval (hCrossIntegral m ξ) P = 0) : aeval w P = 0 := by
  obtain ⟨x, rfl⟩ := u
  rw [aeval_coordinates_eq_eval_aeval, (map_eq_zero_iff _ h).1 ((aeval_coordinates_eq_eval_aeval ξ P).symm.trans z), map_zero]
theorem coordinate_aeval_is_integral (m : T.termModel) : (aeval (R := AlgNumbers) m.z).toRingHom.IsIntegral := fun a => by
  obtain ⟨P, p, q, r⟩ := m.exists_polynomial_simple_root a
  obtain ⟨Q, rfl, -, k⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := AlgNumbers) m.z).toRingHom) P).2 fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
  exact ⟨Q, k, (Polynomial.eval_map _ _).symm.trans q⟩
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem val (id : LatticeIndexBound) : DiscreteValueAndLogHeightBounds (hxPolar F) := fun T m R h ξ x f d gen fx n r => by
  let s := scaleOfGrowthBound g h.1
  have : levelPowerOperator s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have lc := map_mem_ideal_span_of_aeval_eq_zero (s := s) (τ := Unit) (c := fun _ => T.ev ξ f / T.ev ξ d) g id (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) (predicate_bound_mono h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen)
    fun _ => (r ()).imp fun _ q => ⟨permutation_expansion_mono q.1 (s.up (i := 0)), q.2⟩
  have n' : T.ev ξ d ≠ 0 := fun z => n (by rw [(map_eq_zero_iff _ gen).1 z, map_zero])
  have := fun Q : {Q // productCoeff (s.affineLineGrading 12) Q ∧ eval (Sum.elim (hCrossIntegral m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0} => (Place2.of_dist_le2 (s := s) (bounded_polynomial_eval3 Q.2.1)).comp
  refine output (s := s) g (fun w => ∀ Q : {Q // productCoeff (s.affineLineGrading 12) Q ∧ eval (Sum.elim (hCrossIntegral m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0},
    eval (Sum.elim w.1 fun _ => w.2) Q.1 = 0) 99 (fun ⟨_, a, z⟩ => ?_) (Set.Finite.countable ?_)
  · obtain ⟨Q, rfl⟩ := lift a
    obtain ⟨u, N, e⟩ := rescaleUnit (L := ℂ) m.z f d Q
    refine (eval_map _ _ _).trans ((e _ n).trans ?_)
    rw [(map_eq_zero_iff _ gen).1 ((div_eq_zero_iff.1 ((e _ n').symm.trans ((eval_map _ _ _).symm.trans z))).resolve_right
      (pow_ne_zero _ n')), map_zero, zero_div]
  obtain ⟨p, p1, p2⟩ := coordinate_aeval_is_integral m f
  obtain ⟨H, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 fx)
  have e : ∀ (x : T.X) (y : ℂ), aeval (Sum.elim (hCrossIntegral m x) fun _ : Unit => y) (p.eval₂ (rename .inl).toRingHom (rename .inl H * X (.inr ()))) =
      p.eval₂ ((T.ev x).toRingHom.comp (aeval m.z).toRingHom) (T.ev x (aeval m.z H) * y) := fun x y =>
    (Polynomial.hom_eval₂ _ _ (aeval (R := AlgNumbers) (Sum.elim (hCrossIntegral m x) fun _ : Unit => y)).toRingHom _).trans (congrArg₂ (p.eval₂ · ·)
      (RingHom.ext fun P => (aeval_rename _ _ _).trans (aeval_coordinates_eq_eval_aeval x P))
      ((map_mul _ _ _).trans (congrArg₂ _ ((aeval_rename _ _ _).trans (aeval_coordinates_eq_eval_aeval x H)) (aeval_X _ _))))
  have z := lc _ ((e ξ _).trans ((congrArg (p.eval₂ _) (mul_div_cancel₀ (T.ev ξ f) n')).trans
    ((Polynomial.hom_eval₂ _ _ (T.ev ξ).toRingHom f).symm.trans (by rw [p2, map_zero]))))
  exact ((Polynomial.finite_setOf_isRoot (p1.map _).ne_zero).preimage (mul_right_injective₀ n).injOn).subset fun y u =>
    (Polynomial.eval_map _ _).trans ((e x y).symm.trans ((eval_map _ _ _).symm.trans ((Ideal.span_le (I := RingHom.ker
      (eval (Sum.elim (hCrossIntegral m x) fun _ => y)))).2 (fun Q v => u ⟨Q, v⟩) z)))
omit g in
theorem algebraic_over_selected_coordinates {x I τ} (n : T.ev x (m.z (I 0) * m.J I) ≠ 0) (t : InputCodeIndex m x I τ) (f : T.R) :
    IsAlgebraic (Algebra.adjoin AlgNumbers (Set.range (m.z ∘ I))) f := by
  obtain ⟨-, -, -, -, k⟩ := importedConstantZero.chart2 m I fun z => n (by rw [z, map_zero])
  refine slice_dimension_reduction T.ι iota_injective (algebraicIndependent_iff.2 fun P z => map_injective _ (algebraMap AlgNumbers ℂ).injective
    (MvPolynomial.funext fun w => ?_)) fun D d z => ?_
  · have : ((coeToMvPowerSeries.algHom ℂ).restrictScalars AlgNumbers).comp (aeval fun b => C (hCrossIntegral m x (I b)) + X b) = τ.comp (aeval (m.z ∘ I)) :=
      MvPolynomial.algHom_ext fun b => by simp [t.2, hCrossIntegral]
    have := congrArg ((aeval fun b => w b - hCrossIntegral m x (I b)).restrictScalars AlgNumbers)
      (show aeval (fun b => C (hCrossIntegral m x (I b)) + X b) P = 0 by simpa [z] using AlgHom.congr_fun this P)
    rw [comp_aeval_apply] at this
    simpa [aeval_def] using this
  · have d' : IsDerivationAlong2 T.ι (D ∘ T.ι) := ⟨fun a b => (congrArg D (map_add _ a b)).trans (d.1 _ _), fun a b => (congrArg D (map_mul _ a b)).trans (d.2 _ _)⟩
    obtain ⟨ψ, e⟩ := d'.hom
    exact d'.curve_valuation_ratio_cases (A := m.A ⊤ ⊤) iota_injective (fun a => (e _).2.symm.trans (congrArg TrivSqZeroExt.snd (m.aLeM
      (S := ψ.eqLocus ((TrivSqZeroExt.inlHom _ _).comp T.ι)) (fun c _ => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (importedConstantZero.derivation_algebraMap_eq_zero3 d c)))
      (fun i => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (k D d z i))) a.2))) (m.isIntegral_over_A_top f).isAlgebraic
theorem binomialMatrix (noether_normalization2 : PrimeAvoidanceFiniteness F) (partitionEntropy : BoundedIntegralProps F) (boundedDenominator_holds2 : IntegralEvaluationRangeCoefficientBound F) : AnalyticRelationPropagation (hxPolar F) := fun T m R h x I τ f b xs n t sf => by
  classical
  let s := scaleOfGrowthBound g h.1
  have : levelPowerOperator s (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have : levelPowerOperator s T.n 0 := ⟨h.2.2.2.1⟩
  have := adjugateTracePairing (s := s) g
  obtain ⟨ξ, gen⟩ := (noether_normalization2 T m R h).2.1
  have := (IsBoundedDefinable.of_dist_le2 (s := s) (R := s.affineLineGrading 1) (boundedDenominator_holds2 T m R h Unit (fun _ => f) (le_affineLineGrading_of_le s _ 0) fun _ => sf)).comp
  obtain ⟨P, p1, p2, y, hySpec⟩ := output (s := s) g (fun w : (Fin (T.n + 1) → ℂ) × ℂ => ∃ v : m.κ → ℂ,
    (v, fun _ : Unit => w.2) ∈ Set.range (fun x => (hCrossIntegral m x, fun _ : Unit => T.ev x f)) ∧ v ∘ I = w.1) 20 ⟨_, ⟨ξ, rfl⟩, rfl⟩
    ((eval2 (algebraic_over_selected_coordinates n t f) gen).countable.mono (by
      rintro y ⟨v, ⟨x, e⟩, u⟩
      obtain rfl : hCrossIntegral m x = v := congrArg Prod.fst e
      exact ⟨T.ev x, fun a v => AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact congrFun u i) v, congrFun (congrArg Prod.snd e) ()⟩)) (by decide) ()
  refine jets (s := s) g (le_affineLineGrading_of_le s _ _) (y := hCrossIntegral m x ∘ I) (fun i => alg_bound_mono (xs (I i.1, ())) (s.up (i := 0))) (t.1 f ▸ bounded_values_of_bounded_dependence (s := s) (j := 1) g
    (fun i => alg_bound_mono (xs i) (s.up (i := 0))) (((partitionEntropy T m R h f).2 sf).1 x)) p1 hySpec ?_ (b, ())
  obtain ⟨P, rfl⟩ := lift p1
  have : aeval (Sum.elim (fun i => m.z (I i.1)) fun _ => f) P = 0 := (map_eq_zero_iff _ gen).1 ((comp_aeval_apply _ _ _).trans
    ((congrArg (aeval · P) (funext (by rintro (_ | _) <;> rfl))).trans ((eval_map _ _ _).symm.trans p2)))
  rw [aeval_map_algebraMap, ← map_zero τ, ← this, comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Sum.rec (fun i => (t.2 _).symm) fun _ => rfl))
theorem shiftDerivation (id : LatticeIndexBound) (mem_roots_map_of_eval_eq_zero : AlgRelTransitivity F) : existsWeightZeroQuotient (hxPolar F) := fun T m R h ξ e t t' gen he r => by
  classical
  let s := scaleOfGrowthBound g h.1
  by_cases d0 : (of fun a b => T.d a (t b)).det = 0
  · unfold AuxiliaryBounds.detPowerForm
    rw [d0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, div_zero, map_zero]
    exact fun _ => ⟨X (.inr ()), poly_bound_X (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods 99)) _, eval_X _, 1, (eval_X _).trans_ne one_ne_zero⟩
  have : levelPowerOperator s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have : levelPowerOperator s T.n 0 := ⟨h.2.2.2.1⟩
  have : levelPowerOperator s T.k 0 := ⟨h.2.2.2.2.1⟩
  have := adjugateTracePairing (s := s) g
  let E : T.Ω →ₐ[AlgNumbers] ℂ := ⟨e, fun c => (he _).trans ((T.ev ξ).commutes c)⟩
  let c : m.κ ⊕ Fin T.n ⊕ Fin T.n → T.Ω := Sum.elim (T.ι ∘ m.z) (T.φ ∘ Sum.elim t t')
  have r' : ∀ j, firstRadius ℂ (s.affineLineGrading j) (hCrossIntegral m ξ) fun l => e (c (.inr l)) := fun j => by
    rintro ⟨b | b, -⟩
    exacts [(r (b, .inl ())).imp fun _ q => ⟨permutation_expansion_mono q.1 (s.up (i := 0)), q.2⟩, (r (b, .inr ())).imp fun _ q => ⟨permutation_expansion_mono q.1 (s.up (i := 0)), q.2⟩]
  have hEvalMap : ∀ P : MvPolynomial _ AlgNumbers, eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) (map (algebraMap AlgNumbers ℂ) P) = E (aeval c P) := fun P =>
    (eval_map _ _ _).trans ((congrArg (aeval · P) (funext (Sum.rec (fun i => (he _).symm) fun _ => rfl))).trans
      (comp_aeval_apply _ E P).symm)
  have lc := map_mem_ideal_span_of_aeval_eq_zero (s := s) g id (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) (predicate_bound_mono h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen) (r' 1)
  generalize hN : (of fun a b => T.d a (t b)) = N at d0
  have ex : ∀ a, ∃ D, IsDerivationAlong2 (RingHom.id _) D ∧ ∀ y, D (T.φ y) = T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y) := fun a => by
    obtain ⟨ψ, p⟩ := IsDerivationAlong2.hom (i := T.φ) (δ := fun y => T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y))
      ⟨fun u v => by simp [dotProduct, mul_add, Finset.sum_add_distrib], fun u v => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]⟩
    exact (exists_derivation_extension8 T.φ.injective ψ fun y => (p y).1).imp fun D q => ⟨q.1, fun y => (q.2 y).trans (p y).2⟩
  choose D d1 d2 using ex
  have := fun (Q : {Q // productCoeff (s.affineLineGrading 12) Q ∧ eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) Q = 0}) l =>
    (Place2.of_dist_le2 (s := s) (bounded_polynomial_eval3 (bounded_derivative_coeff Q.2.1 l))).comp
  have hZeroSet : ∀ a (Q : {Q // productCoeff (s.affineLineGrading 12) Q ∧ eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) Q = 0}),
      ∑ l, e (D a (c l)) * eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) (pderiv l Q.1) = 0 := fun a ⟨_, u, z⟩ => by
    obtain ⟨Q, rfl⟩ := lift u
    have := congrArg e (chain_of_normal (d1 a) (importedConstantZero.derivation_algebraMap_eq_zero3 (d1 a)) c Q)
    rw [(map_eq_zero E).1 ((hEvalMap Q).symm.trans z), (d1 a).topPath, map_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun l _ => by rw [pderiv_map, hEvalMap, map_mul]; rfl).trans this.symm
  have t1 : ∀ a b, e (D a (c (.inr (.inl b)))) = (1 : Matrix _ _ ℂ) a b := fun a b => by
    have := congrFun₂ (nonsing_inv_mul N (Ne.isUnit d0)) a b
    rw [show c (.inr (.inl b)) = T.φ (t b) from rfl, d2, show (N⁻¹ a ⬝ᵥ fun l => T.d l (t b)) = (N⁻¹ * N) a b by rw [← hN]; rfl, this]
    simp [one_apply, apply_ite]
  refine mem_roots_map_of_eval_eq_zero _ _ (s.affineLineGrading 98) (s.exists_model_with_given_periods _) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) _ _ _ (r' 98) (output (s := s) g
    (fun w : ((m.κ → ℂ) × (Fin T.n ⊕ Fin T.n → ℂ)) × ℂ => ∃ V : Fin T.n → m.κ ⊕ Fin T.n ⊕ Fin T.n → ℂ,
      (∀ a (Q : {Q // productCoeff (s.affineLineGrading 12) Q ∧ eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) Q = 0}),
        ∑ l, V a l * eval (Sum.elim w.1.1 w.1.2) (pderiv l Q.1) = 0) ∧ (∀ a b, V a (.inr (.inl b)) = (1 : Matrix _ _ ℂ) a b) ∧
      w.2 = (of fun a b => V a (.inr (.inr b))).det ^ T.k) 98 ⟨fun a l => e (D a (c l)), hZeroSet, t1, ?_⟩
    ((Set.countable_singleton ((of fun a b => e (D a (c (.inr (.inr b))))).det ^ T.k)).mono ?_))
  · rw [AuxiliaryBounds.detPowerForm, AuxiliaryBounds.detPowerForm, hN, mul_div_mul_left _ _ ((map_ne_zero_iff _ iota_injective).2 T.hNeZeroUnit.1), ← map_div₀, mul_div_mul_left _ _ T.h.ne_zero,
      ← div_pow, div_eq_inv_mul, ← Ring.inverse_eq_inv, ← det_nonsing_inv, ← det_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det]
    exact congrArg (·.det ^ _) (Matrix.ext fun a b => congrArg e (d2 a (t' b)).symm)
  · rintro _ ⟨V, v1, v2, rfl⟩
    refine congrArg (·.det ^ _) (Matrix.ext fun a b => sub_eq_zero.1 (tangent_coord_zero_of_derivations E c (fun l => V a l - e (D a (c l))) (fun P z => ?_) (.inr (.inr b))
      fun D' d k => importedConstantZero.derivation_eq_zero2 (hN ▸ d0 :) d (fun b => k (.inr (.inl b)) (sub_eq_zero.2 ((v2 a b).trans (t1 a b).symm))) _))
    simp only [← hEvalMap, ← pderiv_map]
    have := lc P ((eval_map _ _ _).symm.trans ((hEvalMap P).trans (by rw [z, map_zero])))
    generalize map (algebraMap AlgNumbers ℂ) P = Q at this
    refine And.right (a := eval (Sum.elim (hCrossIntegral m ξ) fun l => e (c (.inr l))) Q = 0) ?_
    induction this using Submodule.span_induction with
    | mem Q u => exact ⟨u.2, by simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((v1 a ⟨Q, u⟩).trans (hZeroSet a ⟨Q, u⟩).symm)⟩
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, mul_add, Finset.sum_add_distrib, p.1, p.2, q.1, q.2, add_zero, and_self]
    | smul u _ _ p => simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, p.1, mul_zero, zero_add, mul_left_comm _ (eval _ u),
        ← Finset.mul_sum, p.2, and_self]
theorem discrete_value_and_log_height_bounds : DiscreteValueAndLogHeightBounds (hxPolar F) := val g everyAtom.defectIdeal
theorem derivation_bound_of_transitivity (mem_roots_map_of_eval_eq_zero : AlgRelTransitivity F) : existsWeightZeroQuotient (hxPolar F) := shiftDerivation g everyAtom.defectIdeal mem_roots_map_of_eval_eq_zero

end PureShimuraBounds2.M.AlgebraicRelationsAndJets
