/- Reading edition
Defines polynomial modules of functions with boundary growth bounds and of functions
vanishing to order k at the origin, relating powers of the variable ideal to vanishing
order.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.ChartAmalgamation
open MvPolynomial Metric Filter Topology Asymptotics
abbrev Place2 (e : ℕ) := MvPolynomial (Fin e) ℂ
abbrev ComplexFunction2 (e : ℕ) := (Fin e → ℂ) → ℂ
variable {e a b k : ℕ} {Ω : Set (Fin e → ℂ)} {f g : ComplexFunction2 e} {q : Place2 e}
local instance : Algebra (Place2 e) (ComplexFunction2 e) := (RingHom.pi fun z => eval z).toAlgebra
theorem scaleChain (z) : (q • f) z = eval z q * f z := rfl
theorem groundRelation_eval (rowSchedule : Bornology.IsBounded Ω) (q : Place2 e) : HasHolomorphicBoundaryBound Ω a (eval · q) := ⟨(AnalyticOnNhd.eval_mvPolynomial q).differentiableOn.mono
  (Set.subset_univ _), (rowSchedule.isCompact_closure.exists_bound_of_continuousOn ((continuous_eval q).norm.mul
    ((continuous_infDist_pt Ωᶜ).pow a)).continuousOn).imp fun _ c z m => (Real.le_norm_self _).trans (c z (subset_closure m))⟩
theorem groundRelation_mul : HasHolomorphicBoundaryBound Ω a f → HasHolomorphicBoundaryBound Ω b g → HasHolomorphicBoundaryBound Ω (a + b) (f * g) := fun ⟨h, C, c⟩ ⟨h', C', c'⟩ => ⟨h.mul h', C * C', fun z m => by
  have := infDist_nonneg (x := z) (s := Ωᶜ)
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c z m) (c' z m) (by positivity) (le_trans (by positivity) (c z m))⟩
def AnalyticDeformation (rowSchedule : Bornology.IsBounded Ω) (a : ℕ) : Submodule (Place2 e) (ComplexFunction2 e) where
  carrier := {f | HasHolomorphicBoundaryBound Ω a f}
  zero_mem' := ⟨differentiableOn_const 0, 0, fun _ _ => by simp⟩
  add_mem' := fun ⟨h, C, c⟩ ⟨h', C', c'⟩ => ⟨h.add h', C + C', fun z m => (mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (pow_nonneg infDist_nonneg _)).trans ((add_mul _ _ _).trans_le (add_le_add (c z m) (c' z m)))⟩
  smul_mem' q _ h := zero_add a ▸ groundRelation_mul (groundRelation_eval rowSchedule q) h
def HasPermutationExpansion (Ω : Set (Fin e → ℂ)) : Submodule (Place2 e) (ComplexFunction2 e) where
  carrier := {f | ∃ q, ∀ z ∈ Ω, f z = eval z q}
  zero_mem' := ⟨0, fun _ _ => (map_zero _).symm⟩
  add_mem' := fun ⟨q, h⟩ ⟨q', h'⟩ => ⟨q + q', fun z m => by rw [map_add, ← h z m, ← h' z m]; rfl⟩
  smul_mem' := fun q _ ⟨q', h⟩ => ⟨q * q', fun z m => by rw [map_mul, ← h z m]; rfl⟩
theorem mul_isBigO_of_continuousAt (h : ContinuousAt f 0) (o : g =O[𝓝 0] fun z => ‖z‖ ^ k) : (f * g) =O[𝓝 0] fun z => ‖z‖ ^ k :=
  ((h.tendsto.isBigO_one ℝ).mul o).congr_right fun _ => one_mul _
def vanishingOrderSubmodule2 (e k : ℕ) : Submodule (Place2 e) (ComplexFunction2 e) where
  carrier := {f | f =O[𝓝 0] fun z => ‖z‖ ^ k}
  zero_mem' := isBigO_zero _ _
  add_mem' := IsBigO.add
  smul_mem' q _ h := mul_isBigO_of_continuousAt (continuous_eval q).continuousAt h
theorem mem_bigO_zero_of_continuousAt (h : ContinuousAt f 0) : f ∈ vanishingOrderSubmodule2 e 0 := (h.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem idealOfVars_pow_smul_le (k : ℕ) : idealOfVars (Fin e) ℂ ^ k • vanishingOrderSubmodule2 e 0 ≤ vanishingOrderSubmodule2 e k := by
  induction k with
  | zero => exact Submodule.smul_le_right
  | succ k ih =>
    rw [pow_succ', mul_smul]
    refine (smul_mono_right _ ih).trans (Submodule.smul_le.2 fun q h f o => ?_)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    rw [Finset.sum_smul]
    exact sum_mem fun i _ => mul_smul (c i) _ f ▸ Submodule.smul_mem _ _ (((IsBigO.of_norm_le (f := fun z => eval z (X i)) fun z =>
      (eval_X (f := z) i).symm ▸ norm_le_pi_norm z i).mul o).congr_right fun _ => (pow_succ' _ _).symm)
theorem eq_zero_of_homogeneous_vanishing_order (u : q.IsHomogeneous k) (o : q • (1 : ComplexFunction2 e) ∈ vanishingOrderSubmodule2 e (k + 1)) : q = 0 := MvPolynomial.funext fun w => by
  obtain ⟨C, c⟩ := IsBigO.bound o
  have t : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul _ _)).mono_left nhdsWithin_le_nhds
  refine (norm_le_zero_iff.1 (ge_of_tendsto (f := fun t : ℂ => C * ‖w‖ ^ (k + 1) * ‖t‖) (x := 𝓝[≠] 0)
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_)).trans (map_zero _).symm
  filter_upwards [t.eventually c, self_mem_nhdsWithin] with t a n
  have : eval (t • w) q = t ^ k * eval w q := by
    simp only [eval_eq', Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine Finset.sum_congr rfl fun m s => ?_
    rw [show ∑ i, m i = k from (Finsupp.degree_eq_sum m).symm.trans
      ((DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans (u (mem_support_iff.1 s)))]
    ring
  rw [scaleChain, Pi.one_apply, mul_one, this, norm_mul, norm_pow, norm_pow, norm_norm, norm_smul] at a
  exact le_of_mul_le_mul_left (a.trans_eq (by ring)) (pow_pos (norm_pos_iff.2 n) k)
theorem right_base_of_compatible_forms (o : q • (1 : ComplexFunction2 e) ∈ vanishingOrderSubmodule2 e k) : q ∈ idealOfVars (Fin e) ℂ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (mem_pow_idealOfVars_iff _ _).1 (ih (IsBigO.trans o (((continuous_norm.tendsto _).isBigO_one ℝ).mul
      (isBigO_refl (fun z : Fin e → ℂ => ‖z‖ ^ k) _) |>.congr (fun _ => (pow_succ' _ _).symm) fun _ => one_mul _)))
    have m : q - homogeneousComponent k q ∈ idealOfVars (Fin e) ℂ ^ (k + 1) := (mem_pow_idealOfVars_iff _ _).2 fun d s => by
      rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at s
      split_ifs at s with c
      exacts [absurd (sub_self _) s, (h d (mem_support_iff.2 fun z => s ((sub_zero _).trans z))).lt_of_ne' c]
    have := sub_mem o (idealOfVars_pow_smul_le _ (Submodule.smul_mem_smul m (mem_bigO_zero_of_continuousAt (f := 1) continuousAt_const)))
    rw [← sub_smul, sub_sub_cancel] at this
    rwa [eq_zero_of_homogeneous_vanishing_order (homogeneousComponent_isHomogeneous k q) this, sub_zero] at m
theorem binomialMatrix (h : AnalyticAt ℂ f 0) (k : ℕ) : ∃ q : Place2 e, (fun z => f z - eval z q) ∈ vanishingOrderSubmodule2 e k := by
  obtain ⟨s, h⟩ := h
  refine ⟨∑ n ∈ Finset.range k, ∑ r : Fin n → Fin e, (∏ i, X (r i)) * C (s n fun i => Pi.single (r i) 1),
    (h.isBigO_sub_partialSum_pow k).congr_left fun y => ?_⟩
  simp only [zero_add, FormalMultilinearSeries.partialSum, map_sum, map_mul, map_prod, eval_X, eval_C]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  conv_lhs => rw [pi_eq_sum_univ' y]
  rw [ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

theorem vanishing_order_statement_holds : vanishingFunctionFromDivision := fun he e Ω a m μ l o hO rowSchedule z0 a0 hA0Aux hb => by
  let 𝔪 := idealOfVars (Fin e) ℂ
  let I : Ideal (Place2 e) := .span (Set.range fun j => X j ^ μ)
  have hXPowMem : ∀ j, X j ^ μ ∈ I := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ν, hν⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := 𝔪) (J := I) (Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩; exact ⟨μ, hXPowMem j⟩)) (IsNoetherian.noetherian _)
  have hLeSupSmul : AnalyticDeformation rowSchedule a ≤ HasPermutationExpansion Ω ⊔ 𝔪 • AnalyticDeformation rowSchedule a := fun f h => by
    obtain ⟨g, g1, g2⟩ := he e Ω a f o hO rowSchedule z0 a0 h
    exact Submodule.mem_sup.2 ⟨_, ⟨C (f 0), fun z u => by simp [g2 z u, scaleChain]⟩, ∑ j, (X j : Place2 e) • g j,
      sum_mem fun j _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩) (g1 j), sub_add_cancel _ _⟩
  have it : ∀ k, AnalyticDeformation rowSchedule a ≤ HasPermutationExpansion Ω ⊔ 𝔪 ^ k • AnalyticDeformation rowSchedule a := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (sup_le le_sup_left ((smul_mono_right _ hLeSupSmul).trans (by
        rw [Submodule.smul_sup, pow_succ, mul_smul]; exact sup_le_sup_right Submodule.smul_le_right _)))
  have hPowSmulLe : ∀ k, 𝔪 ^ k • AnalyticDeformation rowSchedule a ≤ vanishingOrderSubmodule2 e k := fun k => (smul_mono_right _ fun f (h : HasHolomorphicBoundaryBound Ω a f) =>
    mem_bigO_zero_of_continuousAt (h.1.continuousOn.continuousAt (o.mem_nhds z0))).trans (idealOfVars_pow_smul_le k)
  have v0 : ∀ f ∈ 𝔪 • AnalyticDeformation rowSchedule a, f 0 = 0 := fun f h => (IsBigO.eq_zero_imp (hPowSmulLe 1 (by rwa [pow_one]))).self_of_nhds (by simp)
  have g1 : ∀ a, 1 ∈ AnalyticDeformation rowSchedule a := fun a => (funext fun z => map_one (eval z) : (eval · (1 : Place2 e)) = 1) ▸ groundRelation_eval (a := a) rowSchedule 1
  choose s hs r hr E using fun i => Submodule.mem_sup.1 (it (ν + 1) (hA0Aux i))
  choose p hp using hs
  replace E : ∀ i, ∀ z ∈ Ω, l i z = eval z (p i) + r i z := fun i z u => by rw [← E i, ← hp i z u]; rfl
  obtain ⟨u, u1, hSmulLe⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔪) (N := Ideal.span (Set.range p))
    (IsNoetherian.noetherian I) le_rfl (Ideal.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, binomialIndex, hBinomialChoice⟩ := hb j
      choose B hB using fun i => binomialMatrix (binomialIndex i) (ν + 1)
      refine Submodule.mem_sup.2 ⟨∑ i, B i * p i, Ideal.mem_span_range_iff_exists_fun.2 ⟨B, rfl⟩, _,
        Ideal.mul_mono_right hν (pow_succ' 𝔪 ν ▸ right_base_of_compatible_forms ?_), add_sub_cancel _ _⟩
      refine IsBigO.congr' (sum_mem (S := vanishingOrderSubmodule2 e (ν + 1)) (t := Finset.univ) fun i _ => add_mem (Submodule.smul_mem _ (p i) (hB i))
        (mul_isBigO_of_continuousAt (binomialIndex i).continuousAt (hPowSmulLe _ (hr i)))) ?_ .rfl
      filter_upwards [hBinomialChoice, o.mem_nhds z0] with z c d
      simp only [scaleChain, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply, map_sub, map_sum, map_mul, map_pow, eval_X, c, E _ z d,
        mul_one, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring))
  replace hSmulLe : ∀ q ∈ I, ∃ c : _ → Place2 e, ∑ i, c i * p i = u * q := fun q h =>
    Ideal.mem_span_range_iff_exists_fun.1 (hSmulLe (Submodule.smul_mem_pointwise_smul q u I h))
  have k : ∀ x ∈ I • 𝔪 • AnalyticDeformation rowSchedule a, ∃ M : Fin m → ComplexFunction2 e, (∀ k, M k ∈ 𝔪 • AnalyticDeformation rowSchedule a) ∧ u • x = ∑ k, p k • M k := fun x h =>
    Submodule.smul_induction_on h (fun q h f n => (hSmulLe q h).elim fun c d => ⟨fun k => c k • f, fun _ => Submodule.smul_mem _ _ n, by
      simp only [smul_smul, ← d, Finset.sum_smul, mul_comm]⟩) fun _ _ ⟨M, a, b⟩ ⟨M', a', b'⟩ => ⟨M + M', fun k => add_mem (a k) (a' k), by
        simp only [smul_add, b, b', Pi.add_apply, Finset.sum_add_distrib]⟩
  choose M hMemSpan7 M2 using fun i => k (r i) (Submodule.smul_mono_left hν (by rw [← mul_smul, ← pow_succ]; exact hr i))
  let T : Matrix (Fin m) (Fin m) (ComplexFunction2 e) := .diagonal (fun _ => u • 1) + .of M
  have hEvalSmulDet : ∀ z, (u • T.det) z = eval z u * (.diagonal (fun _ => eval z u) + Matrix.of fun i k => M i k z).det := fun z =>
    congrArg (eval z u * ·) (((Pi.evalRingHom _ z).map_det T).trans (congrArg _ (Matrix.ext fun i k => by
      by_cases c : i = k <;> simp [T, c, scaleChain])))
  have u0 : eval 0 u = 1 := by simpa [scaleChain, sub_eq_zero] using v0 _ (Submodule.smul_mem_smul u1 (g1 a))
  refine ⟨u • T.det, (AnalyticDeformation rowSchedule _).smul_mem u ?_, by
    rw [hEvalSmulDet, u0, show (Matrix.of fun i k => M i k 0) = 0 from Matrix.ext fun i k => v0 _ (hMemSpan7 i k)]; simp, fun z d n c => by_contra fun t => ?_⟩
  · have : ∀ (f : Fin m → ComplexFunction2 e) (s : Finset _), (∀ i, HasHolomorphicBoundaryBound Ω a (f i)) → HasHolomorphicBoundaryBound Ω (s.card * a) (∏ i ∈ s, f i) := fun f s h => by
      induction s using Finset.cons_induction with
      | empty => exact g1 _
      | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]; exact groundRelation_mul (h i) ih
    rw [Matrix.det_apply]
    refine sum_mem fun σ _ => zsmul_mem ((congrArg (fun n => HasHolomorphicBoundaryBound Ω (n * a) _) (Finset.card_fin m)).mp (this (fun i => T (σ i) i) _ fun i =>
      (AnalyticDeformation rowSchedule a).add_mem ?_ (Submodule.smul_le_right (hMemSpan7 _ _)))) _
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [Submodule.smul_mem _ _ (g1 a), zero_mem _]
  · rw [hEvalSmulDet, mul_eq_zero, not_or] at t
    have := Matrix.eq_zero_of_mulVec_eq_zero t.2 (v := fun i => eval z (p i)) (funext fun i => by
      have := congrFun (M2 i) z
      simp only [scaleChain, Finset.sum_apply, mul_comm (eval z (p _))] at this
      rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
      exact (congrArg (_ + ·) this.symm).trans (by rw [← mul_add, ← E i z d, c, mul_zero]; rfl))
    refine n (funext fun j => ?_)
    obtain ⟨b, h⟩ := hSmulLe _ (hXPowMem j)
    replace h := congrArg (eval z) h
    simp only [map_sum, map_mul, map_pow, eval_X, show ∀ i, eval z (p i) = 0 from congrFun this, mul_zero, Finset.sum_const_zero] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h.symm).resolve_left t.1)

end PureShimura2.SubdataAndModularForms.ChartAmalgamation
