module

public import AbcConjecture.Foundations.Tiling.GaussianLevels
import AbcConjecture.Foundations.Tiling.RayCharts.Chart
import AbcConjecture.Foundations.Tiling.RayCharts.Lemmas

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def InFrame (r : HeightedRankFunction C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : HeightedRankFunction (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    Framed r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure IsStepSource (r : HeightedRankFunction C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.BelowC u c₀
  kill : ∀ y ≥ (0 : ℝ), r.one ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianTail σ b ≤ r.one ⟨pr 0, 0⟩ ⟨u, 0⟩

structure IsStepTarget (r : HeightedRankFunction C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.BelowR τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.one ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianTail σ b ≤ r.one ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace InFrame
variable {r : HeightedRankFunction C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : InFrame r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : LengthRealization r)
include h hc hr

private theorem exists_chart : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : HeightedRankFunction _ _),
    RayCharts.Chart r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', framed, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨framed, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem one_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chart, -, sq, -⟩ := exists_chart h hc hr
  rw [← hr j, chart.one_eq j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem rel_cut (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b) := by
  obtain ⟨q, ξ, r', chart, -, -, norm⟩ := exists_chart h hc hr
  rw [chart.rel_cut, norm]

theorem rel_cut_inf (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.cut ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (normalCorner p q s a b) := by
  obtain ⟨_, ξ, r', chart, gram, sq, -⟩ := exists_chart h hc hr
  exact chart.rel_cut_inf ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem twoCol (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      twoVal (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chart, -, -, norm⟩ := exists_chart h hc hr
  rw [chart.twoCol j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem twoRow (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      twoVal (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chart, -, -, norm⟩ := exists_chart h hc hr
  rw [chart.twoRow j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem one_eq_row (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chart, -, sq, -⟩ := exists_chart h hc hr
  rw [← hc j, chart.one_eq j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem cut_span (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', chart, -⟩ := exists_chart h hc hr
  exact chart.cut_span ρ j hy c hε

omit h hc hr in
private theorem ker_le_cut (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.cut ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.isGLB_cut _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem source_le_cut (hs : r.Shifts) (j : J) {b : ℝ} {u : C} (below : r.BelowC u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.cut ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', chart, -⟩ := exists_chart h hc hr
  refine (ρ.cut_left hs _ _ _ _).2 ?_
  rintro _ ⟨b'', hb'', rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between hb''
  have killed : ρ.M.Near atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine RayCharts.near_of_one_le ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [RayCharts.one_shift hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [LengthRealization.low, univ_fin2] using ρ.le_of_belowC below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.le_of_near (((PreLen.Near.of_le (.of_forall plain)).le_inf killed).trans
    ((PreLen.Near.of_le (.of_forall fun _ => RayCharts.sup_inf_trace_le)).trans (chart.near_cut ρ j c hb)))

theorem cut_eq_source (hs : r.Shifts) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : IsStepSource r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (source_le_cut h hc hr ρ hs j hu.below hu.kill c) (ker_le_cut ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.one ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_sup_left, ρ.rel_one, RayCharts.one_shift hs, sub_zero, hr]
  have rest := RayCharts.rel_le_sub ρ.M.toPreLen le_sup_right le (rel_cut h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (RayCharts.one_nonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at rest
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 rest))

omit h hr in
private theorem cut_le_target (hs : r.Shifts) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.BelowR τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.cut ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have member : ∀ y ≥ (0 : ℝ), ρ.cut ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.isGLB_cut _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.cut ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using member 0 le_rfl
  have killed : ρ.M.Near atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine RayCharts.near_of_one_le ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [RayCharts.one_shift hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [LengthRealization.high, univ_fin2] using ρ.le_of_belowR below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have near : ρ.M.Near atTop (fun _ => ρ.cut ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (PreLen.Near.of_le ((eventually_ge_atTop 0).mono member)).trans
      (((PreLen.Near.of_le (.of_forall fun _ => le_rfl)).le_inf killed).sup (.of_le (.of_forall fun _ => le_rfl)))
  exact ρ.M.le_of_near (((PreLen.Near.of_le (.of_forall fun _ => plain)).le_inf near).trans
    (.of_le (.of_forall fun y => RayCharts.inf_trace_le (trace y))))

private theorem near_cut_above (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.cut ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b)) :
    ρ.M.Near (𝓝[>] b) (fun _ => Y) fun b' => ρ.cut ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((RayCharts.tendsto_gaussianTail (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * gaussianTail √(G j j) b)
  refine .of_rel_le (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact RayCharts.rel_le_sub ρ.M.toPreLen (ker_le_cut ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (RayCharts.gaussianTail_nonneg _ _)) (rel_cut h hc hr ρ j c b')

theorem cut_eq_target (hs : r.Shifts) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : IsStepTarget r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => cut_le_target hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.cut_mono ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [LengthRealization.high] using ρ.le_of_belowR hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.one ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using one_eq h hc hr j le_rfl c 0
    have split := RayCharts.rel_eq_add_trace ρ.M.toPreLen trace
    rw [ρ.rel_one, ρ.rel_one, plain, RayCharts.one_shift hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_sup_left, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (RayCharts.one_nonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.le_of_near ((near_cut_above h hc hr ρ j hj above len).trans (.of_le (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.le_of_near ((near_cut_above h hc hr ρ j hj mono (rel_cut h hc hr ρ j c b).le).trans
      (.of_le (eventually_mem_nhdsWithin.mono above))))

end InFrame
end AbcFoundations.Tiling
