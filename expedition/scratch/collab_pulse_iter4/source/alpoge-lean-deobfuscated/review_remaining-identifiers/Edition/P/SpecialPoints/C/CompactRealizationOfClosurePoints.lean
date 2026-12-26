/- Reading edition
Lifts polynomial closure points to enlarged coordinate systems and uses integrality and
base hypotheses to derive approximation and compact realization results.
-/

import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.PureShimura.W.WronskianCuspSmallnessAndRegularity
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2 Matrix MvPolynomial PureShimura2.W PureShimura2.W.Closure4 PureShimura2.ModelValuationsAndHeights PureShimura2.ModelValuationsAndHeights.A PureShimura2.ModelValuationsAndHeights.K Filter Topology
open Siegel2 (NonzeroScalarProportional)

theorem mem_closure_of_homogeneous_equations {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : InZariskiClosure X s p) : p ∈ transport2 X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : Datum2} {M w : ℕ} {σ : Type} [Fintype σ] {u : Vec2 D.n ℝ → σ → ℂ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}
theorem exists_extended_closure_point (w0 : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {k : ℕ} (hCoordSpec12 : ∀ i, D.IsAutomorphicForm M (k * 1) (θ · i)) {v : σ → ℂ} (hWitness : v ∈ transport2 D.X 1 u) :
    ∃ v' ∈ transport2 D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => hWitness F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine mem_of_pow_mem4 hT w0 ?_
      rw [← map_pow (toCoordinateRing4 D.X _ _)]
      refine mem_of_integral_homogeneous (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := homogeneous_pow3 (hCoordSpec12 i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (toCoordinateRing4 D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l w0
    have := cayley_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [eval_aeval13] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem commutant_bound_of_pow_sub (c : complementDigitSum D β cd) (down2 : PrimeZeroLocusOpenDense) {r' : ℕ} {θ : Vec2 D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (w0 : 0 < w) (coordForm : ∀ o, D.IsAutomorphicForm M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    transport2 D.X 1 u ⊆ closure (natSmulCancels D.X 1 u) := by
  classical
  intro v hWitness
  obtain ⟨k, hK6, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hK6.ne'
  have hCoordSpec12 : ∀ i, D.IsAutomorphicForm M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : ModelValuationsAndHeights.K.depth4 M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ coordForm o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : Vec2 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.hermitianDomain2 (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.coordForm _
    · rw [mul_comm]; exact hCoordSpec12 _
  obtain ⟨v', v1, v2⟩ := exists_extended_closure_point w0 it hCoordSpec12 hWitness
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨T, t1, t2⟩ := b.model.ratIndicator _ EntrywiseAnalyticAt.P.base_point_mem_domain
  have h1 := down2 _ _ (RingHom.ker_isPrime (toCoordinateRing4 D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cayley_eq_iff.1 h _ ⟨_, EntrywiseAnalyticAt.P.base_point_mem_domain, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cayley_eq_iff.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact inl_mem_of_theta_nonvanishing S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cayley_eq_iff.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem controlledTensor : CompactRealizationReduction := fun bs down2 monoElt f1 D M w κ _ s M0 d3 w0 ⟨coordForm, hUniformBound⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ex monoElt hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, hK6, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := hUniformBound k _ (mul_one k ▸ homogeneous_pow3 ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow hK6.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, hLSpec⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 w0 (fun _ => coordForm _) fun k f h => (hUniformBound k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 hLSpec
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K hKSubset hKCompact hKCondition hp e0 => ?_⟩
  have hContinuousOnK : ContinuousOn s K := (continuousOn_pi.2 fun i => c.continuous_level_four_map (coordForm i).1.1).mono hKSubset
  obtain ⟨δ, δ0, hδ⟩ := hKCompact.exists_forall_le' hContinuousOnK.norm fun k hk => norm_pos_iff.2 (nz k (hKSubset hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (hKCompact.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (hContinuousOnK.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ orbitSet (D.level2 M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (hKCondition y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (act2 γ x) = D.idx5 (γ.1.map Int.cast) x ^ w • s x from funext fun o => (coordForm o).2 γ hγ x (hKSubset hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        commutant_bound_of_pow_sub c down2 b w0 coordForm (fun k f h => hLSpec _ _ k f (ModularFunctionBounds.GradedRelations.grading_rep M0 d3) (ModularFunctionBounds.GradedRelations.mem_coefficientSpace_iff2.2 h)) (nz _ EntrywiseAnalyticAt.P.base_point_mem_domain) (mem_closure_of_homogeneous_equations hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
