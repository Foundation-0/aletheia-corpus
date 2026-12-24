/- Reading edition
Defines Gaussian realizability of a rank relation through a Gram matrix embedding together
with lower and upper cut certificates, and identifies cut subspaces using Gaussian tail
and quadrant probabilities.
-/

module

public import P.Auxiliary.G.GaussianTensorRankFormulasPart2
import P.Auxiliary.G.GaussianRayAgreementModelsPart2
import P.Auxiliary.S.SubobjectRelationAndGaussianTailPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def IsGaussianRealizable (r : TaggedMatrixRank C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : TaggedMatrixRank (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    IsGaussianRank r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure LowerCut (r : TaggedMatrixRank C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.ColumnDominatedBy u c₀
  kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianTail σ b ≤ r.one2 ⟨pr 0, 0⟩ ⟨u, 0⟩

structure UpperCut (r : TaggedMatrixRank C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.RowDominatedBy τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianTail σ b ≤ r.one2 ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace IsGaussianRealizable
variable {r : TaggedMatrixRank C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : IsGaussianRealizable r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : RankRealization r)
include h hc hr

private theorem exists_euclidean_gram_realization : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : TaggedMatrixRank _ _),
    GaussianRayModels.GaussianRayAgreement r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem one_eq_exp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one2 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_euclidean_gram_realization h hc hr
  rw [← hr j, hC.one_eq_exp j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem rel_cut_eq (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_euclidean_gram_realization h hc hr
  rw [hC.rel_cut_eq, hs]

theorem rel_cut_inf_eq (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := exists_euclidean_gram_realization h hc hr
  exact hC.rel_cut_inf_eq ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem pairEval_col (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_euclidean_gram_realization h hc hr
  rw [hC.pairEval_col j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem pairEval_row (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_euclidean_gram_realization h hc hr
  rw [hC.pairEval_row j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem eval_row_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one2 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_euclidean_gram_realization h hc hr
  rw [← hc j, hC.one_eq_exp j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem exists_finite_cut_cover (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_euclidean_gram_realization h hc hr
  exact hC.exists_finite_cut_cover ρ j hy c hε

omit h hc hr in
private theorem base_le_cut (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.cut2 ⟨r₀, 0⟩ (pc j) c b :=
  (RankRealization.isGLB_ray_cut ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem U_le_cut (hs : r.IsEigen) (j : J) {b : ℝ} {u : C} (below : r.ColumnDominatedBy u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_euclidean_gram_realization h hc hr
  refine (RankRealization.isGLB_ray_cut_of_smaller_slopes ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', hBLt, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between hBLt
  have hK : ρ.M.ControlledApprox atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    GaussianRayModels.controlled_approx_of_exp_decay ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [GaussianRayModels.one_eq_exp_mul_of_eigen hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (RankRealization.U_le_sup_low_of_col_relation ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [RankRealization.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact StrictMeasuredSystem.le_of_asymptotic_const ρ.M (l := atTop) <|
    ((MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall hU)).inf_right hK).trans <|
      (MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall fun _ => GaussianRayModels.sup_inf_inter_le_inf_sup)).trans
        (hC.controlled_approx_cut_of_lt ρ j c h1)

theorem U_sup_eq_cut (hs : r.IsEigen) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : LowerCut r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.cut2 ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (U_le_cut h hc hr ρ hs j hu.below hu.kill c) (base_le_cut ρ j c b)
  refine le_antisymm hX (StrictMeasuredSystem.strict _ ?_)
  have hRelBound : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (rel_cut_eq h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.rel_mono_antitone le_sup_left le_rfl))
    rw [RankRealization.rel_U_K_eq_one, GaussianRayModels.one_eq_exp_mul_of_eigen hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at hRelBound
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.rel_mono_antitone hX le_rfl).trans (rel_cut_eq h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem cut_le_inf_sup (hs : r.IsEigen) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.RowDominatedBy τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (RankRealization.isGLB_ray_cut ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.ControlledApprox atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    GaussianRayModels.controlled_approx_of_exp_decay ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [GaussianRayModels.one_eq_exp_mul_of_eigen hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.ControlledApprox atTop (fun _ : ℝ => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall fun _ => le_rfl)).inf_right hK).sup2
    (MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (RankRealization.isGLB_ray_cut ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have hInfLeKernel : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (RankRealization.K_inf_high_le_of_row_relation ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [RankRealization.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact StrictMeasuredSystem.le_of_asymptotic_const ρ.M (l := atTop) <|
    ((MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall fun _ => h0)).inf_right hX).trans
      (MeasuredSystem.ControlledApprox.of_le2 (Eventually.of_forall fun y => GaussianRayModels.inf_sup_le_inf_sup_of_inf_le (hInfLeKernel y)))

private theorem approx_cut_right (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b)) :
    ρ.M.ControlledApprox (𝓝[>] b) (fun _ => Y) fun b' => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * gaussianTail √(G j j) b - Real.exp c * gaussianTail √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * gaussianTail √(G j j) b)).sub
      ((GaussianRayModels.tendsto_gaussian_tail_right (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact GaussianRayModels.rel_le_sub_of_chain ρ.M.toMeasuredSystem (base_le_cut ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (GaussianRayModels.gaussian_tail_nonneg _ _)) (rel_cut_eq h hc hr ρ j c b')

theorem inf_sup_eq_cut (hs : r.IsEigen) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : UpperCut r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => cut_le_inf_sup hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => RankRealization.ray_cut_mono_height_antitone_slope ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have hInfLeKernel : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [RankRealization.high.eq_1] using
      RankRealization.K_inf_high_le_of_row_relation ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := GaussianRayModels.rel_eq_add_rel_inf ρ.M.toMeasuredSystem hInfLeKernel
  have h1 : r.one2 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using one_eq_exp h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - gaussianTail √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [RankRealization.rel_U_K_eq_one, GaussianRayModels.one_eq_exp_mul_of_eigen hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [RankRealization.rel_U_K_eq_one, h1] at e
  refine le_antisymm (StrictMeasuredSystem.le_of_asymptotic_const ρ.M ((approx_cut_right h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (StrictMeasuredSystem.le_of_asymptotic_const ρ.M
    ((approx_cut_right h hc hr ρ j hj hcb (rel_cut_eq h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((MeasuredSystem.rel_le_add_of_le_sup ρ.M.toMeasuredSystem (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [MeasuredSystem.rel_self, zero_add]; exact MeasuredSystem.rel_mono_antitone _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end IsGaussianRealizable
end AuxiliaryTheory.PlanarValuation
