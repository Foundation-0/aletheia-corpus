/- Reading edition
Tracks explicit primitive-recursive bounds on the constants in finiteness, chart,
local-to-global and dual determinant statements. It combines Ackermann-type estimates with
row schedules to produce effective constant bounds.
-/

import P.PureShimura.E.EffectiveConstantBoundsAssembly
import P.PureShimura.A.AlgebraicIntegerSpecializationsAndBounds
import P.PureShimura.T.TranscendenceIntegralityTransfer
import P.PureShimura.B.BoundedAlgebraicRestrictedPolynomialRoots
import P.PureShimura.D.DerivationExtensionsAndConjugateDensity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.F
open MvPolynomial W W.Closure4 A V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
theorem rowSchedule_core_of_family (e c : ℕ) (rel : PureShimuraBounds2.Schedule.rowSchedule (fun h : BoundedSeminormKernelGenerators => h e) c) : PureShimuraBounds2.Schedule.rowSchedule (fun _ : True => exists_bounded_algebraic_multiplier_of_growthDominated e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l hLCondition kY hi hr hd haStep hbStep exists_injective_family_of_distinct_fibers p0 hx H
  obtain ⟨M, m1, hMRelation, hMBound⟩ := growth_and_integrality (Δ := specializationGrowthFactor e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_map_algInt_eq, specializationGrowthFactor, Nat.cast_id] using degree4 _ ω hr (wt := 1) (p := fun o => domainActionMatrix (b o)) fun o => totalDegree_map_algInt_le ((hbStep o).1.trans (mul_one Y).ge)) exists_injective_family_of_distinct_fibers p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (b1 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [b1]
    simp only [Nat.cast_id]
    generalize (e + 1) * (specializationGrowthFactor e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (domainActionMatrix a) (ignoreExtra M fun i => domainActionMatrix (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (evalAlgebraic v a) (ignoreExtra M fun i => evalAlgebraic v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, map_closure2, eval_map_algInt_eq]
  have hDegreeBound : ∀ o, (q o).totalDegree ≤ Y * optionWeights k o := fun o => by
    cases o
    exacts [totalDegree_map_algInt_le (haStep.1.trans (Nat.le_mul_of_pos_right Y hLCondition)), totalDegree_int_combo_le M (fun i => totalDegree_map_algInt_le ((hbStep i).1.trans (mul_one Y).ge)) _]
  have hWeightedEval := isAnalyticallyIrreducible_eval ω (optionWeights k) q
  have hEvalRelation := degree4 _ ω hr hDegreeBound
  rw [hq] at hWeightedEval hEvalRelation
  obtain ⟨d, d0, d1, hDRelation⟩ := rel _ _ (paddedTensor ω) (evalAlgebraic · a) (fun v => ignoreExtra M fun i => evalAlgebraic v (b i)) k (specializationGrowthFactor e (Fintype.card κ) Y)
    ((b1 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (inducedMap e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨hWeightedEval, hEvalRelation, {v ∈ paddedTensor ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ inducedMap e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, neg_one_zpow_mul_self3⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [CramerKernelSpan.mono (hValNe hd Y.cast_nonneg m n1 neg_one_zpow_mul_self3 haStep) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          CramerKernelSpan.ratio_scalar_descends _ _ _ (fun i _ => hValNe hd Y.cast_nonneg m n1 neg_one_zpow_mul_self3 (hbStep i)) (hM _)]⟩, fun J hJCondition P hP z => by
        simp only [← congrFun hq, ← eval_aeval13] at z ⊢
        exact growthBound_scale (jet_block_map_eq_top hi hd) (hLCondition.trans_le kY) hr (totalDegree_aeval_le_of_weighted hDegreeBound hP) fun v m n n1 neg_one_zpow_mul_self3 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hJCondition.trans (by gcongr)))), neg_one_zpow_mul_self3⟩⟩ ⟨id, hMRelation⟩ hMBound
  obtain ⟨d2, d3⟩ := le_of_mem hDRelation (self_mem ω)
  clear hDRelation rel hEvalRelation m1
  rw [rowSchedule]
  generalize b1 e (Fintype.card κ) Y = hBOne at *
  generalize inducedMap e (Fintype.card κ) c Y = G at *
  generalize specializationGrowthFactor e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, CramerKernelSpan.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [ignoreExtra, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ ignoreExtra M fun i => evalAlgebraic ω (b i)‖ ≤ Real.exp hBOne * ‖φ ∘ fun i => evalAlgebraic ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, map_closure2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => evalAlgebraic ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp hBOne.cast_nonneg
theorem rowSchedule_fr_of_core {e n c c' : ℕ} (core : PureShimuraBounds2.Schedule.rowSchedule (fun _ : True => exists_bounded_algebraic_multiplier_of_growthDominated e) c) (hc : ∀ r ≤ n, PureShimuraBounds2.Schedule.PolynomialGrowth2 c' fun x => x * rowSchedule e r c (x * (x * x + x * x))) :
    PureShimuraBounds2.Schedule.rowSchedule (fun h : EmbeddingValuationEquidistribution => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln hIndexBound hSizeCondition _ importedConstantZero hi hr haStep sa' a0 p0 hbStep hx H
  obtain ⟨Y, hQSuccLeY, y2, hYAddTwoBound⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le importedConstantZero, Q.cast_nonneg (α := ℝ)]⟩
  have hOptionCardLeY : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ AlgebraicIntegers := fun o => o.elim a' b'
  let E (f : MvPolynomial κ AlgebraicIntegers) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ AlgebraicIntegers := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => evalAlgebraic v (b l) / evalAlgebraic v (b' l)
  have hESizeBound : ∀ f o, SizeAtMost2 B Q f → SizeAtMost2 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => SizeAtMost2.mono (SizeAtMost2.abelianProd (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (hbStep _).2.1]) (by push_cast; gcongr; exact hOptionCardLeY) (by gcongr; exacts [hOptionCardLeY, by omega])
  have hNuSizeBound : ∀ o, SizeAtMost2 B Q (ν o) := fun o => by cases o; exacts [sa', (hbStep _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have hEvalEQuotient : ∀ v f o, evalAlgebraic v (m o) ≠ 0 → evalAlgebraic v (E f o) = evalAlgebraic v (E a' none) * (evalAlgebraic v f / evalAlgebraic v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, evalAlgebraic v (E a' none * E a' none) ≠ 0 ↔ ∀ o, evalAlgebraic v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have hEvalProductIdentities : ∀ v, (∀ o, evalAlgebraic v (m o) ≠ 0) → ∀ o, evalAlgebraic v (E (ν o) o * E a' none) = evalAlgebraic v (E a' none * E a' none) * β v o ∧
      evalAlgebraic v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = evalAlgebraic v (E a' none * E a' none) ^ (k + 1) * (evalAlgebraic v a / evalAlgebraic v a' * β v o) :=
    fun v q o => by
      have : evalAlgebraic v (ν o) / evalAlgebraic v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, hEvalEQuotient v (ν o) o (q o), hEvalEQuotient v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, evalAlgebraic ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (hbStep _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have hYLeScaledSum : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (hOptionCardLeY.trans hYLeScaledSum) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, hRBound18, hTail16⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(hRBound18 m).1.trans (by omega), (hRBound18 m).2⟩, hTail16⟩)
    (fun o => let ⟨P, p1, p2, hStep16⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (hStep16 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 hYLeScaledSum), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (SizeAtMost2.mono (SizeAtMost2.mul (SizeAtMost2.mul (hESizeBound _ _ haStep) (hESizeBound _ _ (hNuSizeBound o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using SizeAtMost2.abelianProd (s := .range k) fun _ => SizeAtMost2.mul (hESizeBound _ none sa') (hESizeBound _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => SizeAtMost2.mono (SizeAtMost2.mul (hESizeBound _ _ (hNuSizeBound o)) (hESizeBound _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', hQLe19, hIndexPairRelation⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (hEvalProductIdentities ω mω _).1, (hEvalProductIdentities ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero hQLe19 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ hIndexPairRelation⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : evalAlgebraic v (E a' none * E a' none) ≠ 0 := q
      have hQLe19 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (hEvalProductIdentities v hQLe19 l).1 ▸ r l
      have := H v mv (hQLe19 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨hQLe19 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(hEvalProductIdentities v hQLe19 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(hEvalProductIdentities ω mω _).1, (hEvalProductIdentities ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (rowSchedule e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hOptionCardLeY) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [rowSchedule, inducedMap, b1, specializationGrowthFactor])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, CramerKernelSpan.mono (CramerKernelSpan.abelianProd _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (heightLe_prod_option ((nz ω).2 mω) rfl d1 d2) this⟩
theorem primrec_bound_fr_composite {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e r c : ℕ} (_ : e ≤ level10) (_ : r ≤ level10) (_ : c ≤ PureShimuraBounds2.A 5 level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 40 level10) fun x => x * rowSchedule e r c (x * (x * x + x * x)) := by
  simp only [rowSchedule, inducedMap, b1, specializationGrowthFactor]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_›
theorem exists_fr_constant_bound {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e n : ℕ} (a : e ≤ level10) (b : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 41 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : EmbeddingValuationEquidistribution => h e n) c :=
  let ⟨c, l, h⟩ := lattice_kernel_generators_bound hContainsSL a
  ⟨_, PureShimuraBounds2.Setup6.segmentProfile hContainsSL (PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)) le_rfl, rowSchedule_fr_of_core (rowSchedule_core_of_family e c h) fun _ t => primrec_bound_fr_composite hContainsSL a (t.trans b) l⟩
end PureShimura2.ModelValuationsAndHeights.H.F
namespace PureShimura2.ModelValuationsAndHeights.H.F
open MvPolynomial W W.Closure4 A V K
open Siegel2.F (AlgNumbers)
theorem exists_chart_constant_bound {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (model_chart_reduction_bridge_holds : ModelChartReductionBridge) {n : ℕ} (_ : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 5 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : ChartIntegralityStatement => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL, fun D r M w z Δ hn hM E A M' k a y hYCondition M0 d f v => by
  obtain ⟨β, hβ⟩ := (model_chart_reduction_bridge_holds D).1
  obtain ⟨cd, c⟩ := ex model_chart_reduction_bridge_holds hβ
  have S : depth4 M' w z (optionWeights k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ homogeneous_of_dvd_level (E.coordForm _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.squareZeroMap E S (indexWeight E M0 E.pos.2.2.2.1 S.coordForm le_rfl) (subalgebra_eq_top_of_generators2 E M0 S hYCondition) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine coordinate_height_transfer h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize domainComplexDimension D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end PureShimura2.ModelValuationsAndHeights.H.F
namespace PureShimura2.ModelValuationsAndHeights.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem integral_multiple_schedule (e n c : ℕ) (fr : PureShimuraBounds2.Schedule.rowSchedule (fun h : EmbeddingValuationEquidistribution => h e (n + e)) c) : PureShimuraBounds2.Schedule.rowSchedule (fun h : EmbeddingValuationEquidistribution => exists_model_valuation_bound h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', hAnalytic2⟩ := h.analyticOnNhd_of_differentiableOn
  obtain ⟨hQTwoPos4, wQ, hBNonneg⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) AlgebraicIntegers := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) AlgebraicIntegers := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (shiftedPolynomial l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) AlgebraicIntegers) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) AlgebraicIntegers))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, evalAlgebraic v a / evalAlgebraic v a' = v (inl o) / v (inl o') * (∏ i, evalAlgebraic (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, evalAlgebraic (v ∘ ι) (q i) ≠ 0) → ∀ l, evalAlgebraic v (b l) / evalAlgebraic v (b' l) =
      toPoint2 q Q (v ∘ ι) (fun i => evalAlgebraic (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', toPoint2, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, shift_coeff_zero2]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have hFNonzero : ∀ i, f i ≠ 0 := fun i => root_ne_zero_of_const_coeff ((shift_coeff_zero2 (j := i) _ _).trans_ne (h.right_base_of_compatible_forms i).2.1) ((shift_eval_eq _ _ _).trans (r i))
  have u0 : ∀ i, evalAlgebraic (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.right_base_of_compatible_forms i).2.1 (hFNonzero i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.right_base_of_compatible_forms i).2.1 ((h.right_base_of_compatible_forms i).2.2 _ c (sub_eq_zero.1 z))
  have hDivDivEqF : (fun i => evalAlgebraic (ω ∘ j) (q i) / (evalAlgebraic (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.right_base_of_compatible_forms i).2.1
  have exists_injective_family_of_distinct_fibers : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) AlgebraicIntegers} {B' Q'}, SizeAtMost2 B' Q' g → B' ≤ B + Q → Q' ≤ Q → ScaledSizeAtMost (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, ScaledSizeAtMost (B + Q) Q 1 (X i) := fun i => s0 (by simpa using sizeAtMost_X_sub_const i 0) exists_injective_family_of_distinct_fibers hQTwoPos4
  have s2 : ∀ i, ScaledSizeAtMost (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.right_base_of_compatible_forms i).1.sizeAtMost_rename ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have neg_one_zpow_mul_self3 : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 neg_one_zpow_mul_self3 hX
  have hRootMem7 : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ hQTwoPos4, Nat.mul_le_mul_right _ (by omega)⟩
  have hAddQBound : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have hQBound := (Nat.le_mul_self Q).trans hRootMem7.2
  have hCoordsStableAndNonzero : ∀ l, ScaledSizeAtMost (B + Q) Q n₀ (b l) ∧ ScaledSizeAtMost (B + Q) Q n₀ (b' l) ∧ evalAlgebraic (Sum.elim ω fun i => evalAlgebraic (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.right_base_of_compatible_forms i).1.shiftedPolynomial _).sizeAtMost_rename ι) le_rfl le_rfl).mul ((s2 i).pow _)).le exists_injective_family_of_distinct_fibers (by omega), ((s1 _).pow _).le exists_injective_family_of_distinct_fibers (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le exists_injective_family_of_distinct_fibers (by omega), ((s1 _).mul (s0 (sizeAtMost_X_sub_const _ l) exists_injective_family_of_distinct_fibers hQTwoPos4)).le exists_injective_family_of_distinct_fibers (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have hQuotientEvalCondition := e2 (Sum.elim ω fun i => evalAlgebraic (ω ∘ j) (q i) / f i) fun i => (h.right_base_of_compatible_forms i).2.1
  have hQuotientEval := e1 (Sum.elim ω fun i => evalAlgebraic (ω ∘ j) (q i) / f i)
  replace hQuotientEvalCondition := fun l => (hQuotientEvalCondition l).trans (congrArg (toPoint2 q Q (ω ∘ j) · l) hDivDivEqF)
  replace hQuotientEval := hQuotientEval.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) hDivDivEqF)
  rw [hX, ← hQuotientEval, ← funext hQuotientEvalCondition]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using neg_one_zpow_mul_self3.trans hRootMem7.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨isAlgebraicOverCoords_mono5 (h.alg o).1 hQBound,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) hQBound⟩) fun i => (algebraic_bounds_of_root (h.right_base_of_compatible_forms i).1 (h.right_base_of_compatible_forms i).2.1 (r i)).imp (isAlgebraicOverCoords_mono5 · hRootMem7.2)
        (·.le hAddQBound hQBound)) (((s1 _).mul ((derivStable_prod _ s2).pow w)).le exists_injective_family_of_distinct_fibers (by simpa using n1.1))
    (((s1 _).mul ((derivStable_prod _ fun i => s1 _).pow w)).le exists_injective_family_of_distinct_fibers (by simpa using n1.1)) ?_ ?_ hCoordsStableAndNonzero (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (hAnalytic2 N₀).imp fun N ⟨u, K, K0, hAnalytic2⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v hVCondition v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.right_base_of_compatible_forms i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.right_base_of_compatible_forms i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [hQuotientEvalCondition, toPoint2, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := hAnalytic2 (v ∘ inl) (mem_zero_locus_defining_ideal_iff.2 fun R z => (aeval_rename _ _ R).symm.trans (mem_zero_locus_defining_ideal_iff.1 hVCondition _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have hNormProdQuotientBound : ‖∏ i, evalAlgebraic (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (shift_coeff_zero2 (j := i) _ _).trans_ne (t0 i)
      have c1 := (shift_eval_eq _ _ _).trans (g1 i)
      have := estimates6.exists_root_of_pow_eq _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (reciprocal_poly_eval_eq_zero c0 (Polynomial.natDegree_map_le.trans
          (shiftedPolynomial_degree_le.1.trans (h.right_base_of_compatible_forms i).1.1)) c1 (evalAlgebraic (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (root_ne_zero_of_const_coeff c0 c1)), Finset.card_fin] at this
    have hProdEvalFactorization : ∏ i, evalAlgebraic (v ∘ ι) (q i) = (∏ i, evalAlgebraic (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact norm_growth_bound_step r1 K0 g2 hNormProdQuotientBound hProdEvalFactorization
end PureShimura2.ModelValuationsAndHeights.H
namespace PureShimura2.ModelValuationsAndHeights.H.Y
open MvPolynomial W K Filter
open BoundedIntegralClosure (AlgebraicIntegers)
theorem local_to_global_schedule {e n c c' : ℕ} (h1 : PureShimuraBounds2.Schedule.rowSchedule (fun h : EmbeddingValuationEquidistribution => exists_model_valuation_bound h e n) c) (h2 : PureShimuraBounds2.Schedule.PolynomialGrowth2 c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    PureShimuraBounds2.Schedule.rowSchedule (fun h : IntegralScalingExists => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨hQTwoPos4, wQ, hBNonneg⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have hXNonneg : 0 ≤ X := hX ▸ by positivity
  have rowSchedule : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right hBNonneg
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 wQ).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.right_base_of_compatible_forms i).2.1
  have n1 := fun i => (h.right_base_of_compatible_forms i).1.1
  have neg_one_zpow_mul_self3 := fun i => (h.right_base_of_compatible_forms i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have hRootMem7 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (htPos2 q x i).roots := fun i c => (mem_roots_rootPolynomial_iff (n0 i)).2 (neg_one_zpow_mul_self3 i _ c (by simp))
  let F := Fintype.piFinset fun i => (htPos2 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ IsRootTuple q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (mem_roots_rootPolynomial_iff (n0 i)))
  have hz : ∀ s ⊆ F, IsBoundedAlgebraic ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (isBoundedAlgebraic_prod s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (card_roots_restrict_le_totalDegree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have hDivSubSwap : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) rowSchedule)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (htPos2 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (hRootMem7 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (htPos2 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (mem_valuation_subring_of_bounded (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, normalized_coeff_mem_subring (O := O.toSubring) (rootPolynomial_coeff_zero_ne_zero (n0 i)) (k i) _, (congrArg (· ∈ O) (hDivSubSwap _ i l)).mpr (neg_mem (k i _ (hRootMem7 i l)))]
  · choose f m k using fun i => (htPos2 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (hRootMem7 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (htPos2 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 rowSchedule)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (norm_coeff_ratio_le (rootPolynomial_coeff_zero_ne_zero (n0 i)) ((natDegree_restrict_le_totalDegree i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (hDivSubSwap _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (hRootMem7 i l)).trans t')]
theorem primrec_bound_local_global {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e c : ℕ} (_ : e ≤ level10) (_ : c ≤ PureShimuraBounds2.A 42 level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 60 level10) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_›
theorem exists_local_global_constant {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e n : ℕ} (a : e ≤ level10) (b : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 60 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : IntegralScalingExists => h e n) c :=
  let ⟨c, l, h⟩ := F.exists_fr_constant_bound (PureShimuraBounds2.Setup6.hundred_le_lam (j := 1) hContainsSL) (PureShimuraBounds2.Setup6.standardProductBasis a) (PureShimuraBounds2.Setup6.ad (j := 0) hContainsSL b a)
  ⟨_, le_rfl, local_to_global_schedule (integral_multiple_schedule e n c h) (primrec_bound_local_global hContainsSL a (l.trans_eq PureShimuraBounds2.Setup6.A_comp_eq_add))⟩
end PureShimura2.ModelValuationsAndHeights.H.Y
namespace PureShimura2.ModelValuationsAndHeights.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
theorem dual_bound_of_schedules {e c c₁ c₂ : ℕ} (ar : PureShimuraBounds2.Schedule.rowSchedule (fun h : DerivationBound => h e) c₁) (rk : PureShimuraBounds2.Schedule.rowSchedule (fun h : algebraicTransitivity => h e) c₂) (hc : PureShimuraBounds2.Schedule.PolynomialGrowth2 c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    PeriodTranscendenceBound e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd hAuxInput hCoordWeight h₀ hFinalInput
  obtain ⟨E, _, m, l⟩ := bigraded_power_criterion d E₀ hF hb fd hAuxInput hCoordWeight
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (shiftedPolynomial j (q j)).map (evalAlgebraic x) ≠ 0 := fun j y => (h j).2.1 ((shift_coeff_zero2 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have hRootImpliesBound : ∀ j f, ((shiftedPolynomial j (q j)).map (evalAlgebraic x)).eval f = 0 → firstRadius Q x f := fun j f =>
    isAlgebraicOverCoords_of_poly (z j) (shiftedPolynomial_degree_le.1.trans (h j).1) fun n => (shiftedPolynomial_degree_le.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := hFinalInput.1 O
    obtain ⟨ε, -, y⟩ := degree_blockSum_ge (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (finiteDimensional_and_logDerivIntegral_adjoin d E l (fun j => m _ (h₀ j).1)
        (hRootImpliesBound j _ ((shift_eval_eq _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, logDerivMatrixDet]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((shiftedPolynomial j (q j)).map (evalAlgebraic x)).roots.toFinset
  refine (exists_small_exceptional_set (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (shiftedPolynomial_degree_le.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => isAlgebraicOverCoords_mono5 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      isAlgebraicOverCoords_mono5 (hRootImpliesBound j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := hFinalInput.2 φ
  obtain ⟨ε, e1, y⟩ := degree_blockSum_ge (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((shift_eval_eq _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * logDerivMatrixDet δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * logDerivMatrixDet δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have hQLe19 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem primrec_bound_dual {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e c₁ c₂ : ℕ} (_ : e ≤ level10) (_ : c₁ ≤ PureShimuraBounds2.A 3 level10) (_ : c₂ ≤ PureShimuraBounds2.A 3 level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 20 level10) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_›
theorem exists_dual_constant_bound {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (tb : zeroTubeVolumeBound) {e : ℕ} (a : e ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 20 level10, PeriodTranscendenceBound e c :=
  let ⟨_, l, h⟩ := LogDerivativeHeights.log_deriv_height_constant_le_A3 hContainsSL tb a
  let ⟨_, l', h'⟩ := AlgebraicTransitivity.alg_transitivity_constant_le_A3 hContainsSL a
  ⟨_, le_rfl, dual_bound_of_schedules h h' (primrec_bound_dual hContainsSL a l l')⟩
end PureShimura2.ModelValuationsAndHeights.H.Y
