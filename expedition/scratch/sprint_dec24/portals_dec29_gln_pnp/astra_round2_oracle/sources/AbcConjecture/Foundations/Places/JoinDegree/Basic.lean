module

public import AbcConjecture.Foundations.Places.JoinDegree.Defs
import AbcConjecture.Foundations.Places.JoinSpan.DifferenceQuotients

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard JoinSpan
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem joinDeg_eq {N : Type} [Alphabet N] [DecidableEq N] (F : LeveledPartitionParty N → M.F) (s : Sys N ρ κ) :
    joinDeg F s = jd s.v (fun i => F (s.x i)) s.β := by
  rw [joinDeg, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hv : HasUnits v)
include hm hv
theorem integrable_joinDegreeIntegrand (y : κ → M.F) (β : κ → ℝ) : Integrable (joinDegreeIntegrand v y β) :=
  joinDegreeIntegrand_eq hm hv y β ▸ Fil.integrable_val_step_sub _
theorem joinDegree_addConst (y : κ → M.F) (β : κ → ℝ) : jd v y β = jd v (fun i => (y i).addConst (β i)) 0 := by
  rw [joinDegree_eq_mean hm hv, joinDegree_eq_mean hm hv]
  congr 1
  ext1
  funext b
  simp only [joinFil_step, Fil.addConst_step, Pi.zero_apply, sub_zero]
private theorem joinDegree_sub_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : jd v y β - jd v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => ValLat.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    Fil.integrable_rel_step ((y i).addConst (β i)) ((y' i).addConst (β i))
  calc jd v y β - jd v y' β = ∫ b, (joinDegreeIntegrand v y β b - joinDegreeIntegrand v y' β b) :=
        (integral_sub (integrable_joinDegreeIntegrand hm hv y β) (integrable_joinDegreeIntegrand hm hv y' β)).symm
    _ ≤ ∫ b, ∑ i, ValLat.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_joinDegreeIntegrand hm hv y β).sub (integrable_joinDegreeIntegrand hm hv y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (length_colSpan_sub_le_rel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Fil.dist_addConst (y i) (y' i) (β i)]
        exact Fil.integral_rel_step_le (L := M.Sub Unit) hm ((y i).addConst (β i)) ((y' i).addConst (β i))
theorem abs_joinDegree_sub_le (y y' : κ → M.F) (β : κ → ℝ) : |jd v y β - jd v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨joinDegree_sub_le_sum_dist hm hv y y' β, by simpa only [dist_comm] using joinDegree_sub_le_sum_dist hm hv y' y β⟩
theorem joinDegree_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * jd v y β := by
  rw [joinDegree_eq_mean hm hv, joinDegree_eq_mean hm hv, joinFil_smul, Fil.mean_smul]
theorem convexOn_joinDegree (y : κ → M.F) : ConvexOn ℝ Set.univ (jd v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := Fil.mean_le_of_step_le
    (joinFil_le_box hv y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [Fil.mean_box, Fil.mean_smul, Fil.mean_smul, ← joinDegree_eq_mean hm, ← joinDegree_eq_mean hm, ← joinDegree_eq_mean hm] at le
end

theorem joinDegree_pair_eq_integral_max (hm : M.mass = 1) (y y' : M.F) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂Fil.law2 y y' := by
  have hv : HasUnits (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have col_one : ∀ U : M.Sub Unit, PP.Sub.col (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (PP.Sub.map_one U)
  have meas : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [joinDegree_eq_mean hm hv, Fil.mean, Fil.law_unique _ (μ := (Fil.law2 y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map meas.aemeasurable (by fun_prop)]
  have step : (joinFil hv (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (joinFil_step hv _ _ b).trans ?_
    simp only [colSpan, col_one, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := Fil.law2 y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Fil.jointLaw_Ici_prod_Ici, Fil.jointLaw_Ici_prod_univ,
    Fil.jointLaw_univ_prod_Ici] at union
  rw [map_measureReal_apply meas measurableSet_Ici, pre, step, sup_comm]
  linarith [ValLat.modular (y.step b) (y'.step (b - ϑ))]
theorem joinDegree_one_eq_sum [DecidableEq ρ] (hm : M.mass = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    jd (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).mean + β j) := by
  have e : ∀ j, (y j).mean + β j = ((y j).addConst (β j)).mean := fun j => by
    rw [Fil.mean_addConst, show mass (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [Fil.mean_eq_integral_val]
  rw [← integral_finsetSum _ fun j _ => Fil.integrable_val_step_sub _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [joinDegreeIntegrand, length_colSpan_one, Finset.sum_sub_distrib, show mass (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_length_colSpan₂ {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteLengthSystem.{u} K) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteLengthSystem.{u} K) (hN : N.mass = 1) (z : A → N.F) (na : ∀ a b, (z a).law {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      HasUnits v → Tendsto (fun i => jd v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (jd v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteLengthSystem.lg (colSpan v fun k => (a k).elim ⊤ (stepAtom (y i)))) l
      (𝓝 (FiniteLengthSystem.lg (colSpan v fun k => (a k).elim ⊤ (stepAtom z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : FiniteLengthSystem.{u} K} (x : A → P.F), FiniteLengthSystem.lg (colSpan v fun k => (a k).elim ⊤ (stepAtom x)) =
      columnSpanLength v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [columnSpanLength]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, stepAtom, Fil.zero_step]
  simp only [read]
  refine tendsto_of_integral (fun i => antitone_columnSpanLength _ _ _) (antitone_columnSpanLength _ _ _)
    (continuousAt_lengthAt _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, Fil.zero_step, hc.le]
    · exact Fil.continuousAt_val_step _ (by simpa [a', hk] using na _ _)
  · simp only [fun i => integral_lengthAt (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_lengthAt hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (hasUnits_fromCols v)).sub (h _ a' _ (hasUnits_fromCols v))).const_sub _

section Laws
variable {N : Type} [Alphabet N] [DecidableEq N] {M : FiniteLengthSystem.{u} ℚ} (hm : M.mass = 1) (Q : LeveledPartitionParty N → Prop)
  (F : LeveledPartitionParty N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem joinDegreeIntegrand_sum_type {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : Sys N ρ κ)
    (s' : Sys N ρ' κ') (b : ℝ) : joinDegreeIntegrand t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      joinDegreeIntegrand s.v (fun i => F (s.x i)) s.β b + joinDegreeIntegrand s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteLengthSystem.lg (colSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteLengthSystem.lg (colSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteLengthSystem.lg (colSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [joinDegreeIntegrand, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem joinDeg_add {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : Sys N ρ κ)
    (s' : Sys N ρ' κ') (h : s.Valid Q) (h' : s'.Valid Q) :
    joinDeg F (s.sum s') = joinDeg F s + joinDeg F s' := by
  rw [joinDeg_eq, joinDeg_eq, joinDeg_eq, jd, jd, jd,
    ← integral_add (integrable_joinDegreeIntegrand hm h.2 _ _) (integrable_joinDegreeIntegrand hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (joinDegreeIntegrand_sum_type F _ s s' b).trans ?_)
  rw [show (s.sum s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, length_colSpan_blockDiagonal]
  simp
theorem joinDeg_mono {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : Sys N ρ κ)
    (s' : Sys N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.Valid Q)
    (h' : s'.Valid Q) (e : p * p' = 1) (e' : p' * p = 1) (hv : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : joinDeg F s' ≤ joinDeg F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [joinDeg_eq, joinDeg_eq]
  refine integral_mono (integrable_joinDegreeIntegrand hm h'.2 _ _) (integrable_joinDegreeIntegrand hm h.2 _ _) fun b => ?_
  rw [joinDegreeIntegrand, joinDegreeIntegrand, card, hv, Matrix.mul_assoc, ← colSpan_map]
  refine sub_le_sub_right ((length_map_le₅ _ _).trans (length_mono₃ (colSpan_mul_le _ _ fun i i' hne => ?_))) _
  rw [(hq i i' hne).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' hne).2 b)
theorem joinDeg_tri {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : Sys N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : Sys N ρ' κ') (h : s.Valid Q) (h' : s'.Valid Q) (h'' : (s.block w s').Valid Q) :
    joinDeg F (s.sum s') ≤ joinDeg F (s.block w s') := by
  rw [joinDeg_add hm Q F s s' h h', joinDeg_eq, joinDeg_eq, joinDeg_eq, jd, jd, jd,
    ← integral_add (integrable_joinDegreeIntegrand hm h.2 _ _) (integrable_joinDegreeIntegrand hm h'.2 _ _)]
  refine integral_mono ((integrable_joinDegreeIntegrand hm h.2 _ _).add (integrable_joinDegreeIntegrand hm h'.2 _ _))
    (integrable_joinDegreeIntegrand hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (joinDegreeIntegrand_sum_type F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (add_le_length_colSpan_fromBlocks s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem joinDeg_raise [DecidableEq ρ] (s : Sys N ρ κ) (c : ℝ) (h : s.Valid Q) :
    joinDeg F (s.withβ fun i => s.β i + c) = joinDeg F s + Fintype.card ρ * c := by
  have hv : HasUnits s.v := h.2
  rw [joinDeg_eq, joinDeg_eq, joinDegree_eq_mean hm hv, mul_comm, ← mass_sub hm, ← Fil.mean_addConst, ← joinFil_raise]
  exact joinDegree_eq_mean hm hv _ _
theorem joinDeg_unit [DecidableEq κ] (s : Sys N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    joinDeg F (s.mulCol i q 0) = joinDeg F s := by
  rw [joinDeg_eq, joinDeg_eq]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [joinDegreeIntegrand, colSpan, Sys.mulCol, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using col_mul (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end AbcFoundations
