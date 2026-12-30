module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.Places

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : CapData B}
  (t : Tables D Z W)

theorem sum_idle_eq_labels_add_pairs : ∑ b, t.idle b = ∑ b, HalfPerimeter (D.vert b) * Real.log (Fintype.card t.Lb) +
    ∑ j, D.len j * Real.log (Fintype.card t.Dm) := by
  simp only [Tables.idle, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem res_entry_empty :
    Res (kr (net (fun _ : B => t.Lb) fun b => atQ V fun q : Q D => q.isLeft ∧ nd D q = b)
      (net (fun _ : D.J => t.Dm) fun j => atQ V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (entry t V ∅) := by
  rw [net, net, kronecker_hiddenSum]
  refine res_hs (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.subst' (fun _ => Classical.arbitrary _) fun h _ x => by simp [entryLocalFactor, Sees]
  have hf : ∀ (h : Ent t) (k : IdleEntryLetters t), entryLocalFactor t V ∅ (.inr q) h (k, Classical.arbitrary _) = ind (k = known t q h) :=
    fun h k => slot_neg t (not_acted_empty q) ..
  rcases q with a | j | j
  · exact Loc.known (known t (.inl a)) _ (fun x k => ind (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [known, nd, Sees]
  · exact Loc.known (known t (.inr (.inl j))) _ (fun x k => ind (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [known, Sees]
  · exact Loc.known (known t (.inr (.inr j))) _ (fun x k => ind (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [known, Sees]

theorem entry_empty_ne_zero : entry t V ∅ ≠ 0 :=
  (res_entry_empty t).ne_zero (kronecker_ne_zero₂ (net_ne_zero _ _) (net_ne_zero _ _))

theorem le_val_entry_empty (F : Flat) (y : V → E2) :
    ∑ b, t.idle b ≤ F.val (at' (entry t V ∅) (D.actPlace y)) := by
  have h := F.res (res_entry_empty t) (D.actPlace y)
  rw [F.mul _ _ _ (net_ne_zero _ _) (net_ne_zero _ _), val_net, val_net] at h
  simpa only [actPlace_image_atQ, posQ_vert, intrinsicVolume_pair_eq_len, sum_idle_eq_labels_add_pairs] using h

def Keeps (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.pairCap j ∈ H
  | q => ¬Acted H q

def entryLocalFactorWithOutputs (H : Finset D.C) : V ⊕ Q D → Ent t × Out t → IdleEntryLetters t × Out t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => slot t (Acted H (.inl a)) (.inl a) (known t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    ind (x.2 j = h.2 j) * if D.pairCap j ∈ H then 1 else ind (x.1 = known t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => ind (x.1 = known t (.inr (.inr j)) h.1) *
    if D.pairCap j ∈ H then t.η j (h.1.1 (D.pairNode j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem acted_leg {H : Finset D.C} {j : D.J} : Acted H (.inr (.inl j)) ↔ D.pairCap j ∈ H := by simp [Acted, partyCap]

omit [Fintype B] [DecidableEq B] in
theorem not_acted_end {H : Finset D.C} {j : D.J} : ¬Acted H (.inr (.inr j)) := by simp [Acted, partyCap]

omit [DecidableEq V] in
theorem entry_eq (H : Finset D.C) : entry t V H = hs (fun _ => 1) (entryLocalFactorWithOutputs t H) := by
  funext x
  simp only [entry, hs, one_mul, Fintype.sum_prod_type (α₁ := Ent t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, entryLocalFactor, entryLocalFactorWithOutputs, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [slot_neg t not_acted_end]
    by_cases hj : D.pairCap j ∈ H
    · simp [slot_pos t (acted_leg.2 hj), hj, post, known, mul_comm]
    · simp [slot_neg t (mt acted_leg.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [entryLocalFactorWithOutputs, ind_neg hj.symm])

theorem entry_res (H : Finset D.C) :
    Res (entry t V H) (kr (kr (net (fun _ : B => t.Lb) fun b => atQ V fun q : Q D => Keeps H q ∧ nd D q = b)
      (net (fun _ : D.J => t.Dm) fun j => atQ V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.pairCap j ∉ H ∧ q = .inr (.inl j))))
      (net t.Dc fun j => atQ V fun q : Q D => q = .inr (.inl j) ∨ (D.pairCap j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [entry_eq, net, net, net, kronecker_hiddenSum, kronecker_hiddenSum]
  refine res_hs (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.ofRel (equivalence_prod (equivalence_prod (sees_equivalence _ p) (sees_equivalence _ p))
    (sees_equivalence _ p)) id (entryLocalFactorWithOutputs t H p) ?_ (fun h _ y => by rw [ind_and, ind_and]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : Acted H (.inl a)
    · simp [entryLocalFactorWithOutputs, slot_pos t ha, post]
    · simp [entryLocalFactorWithOutputs, known, hl (D.node a) (inr_mem_atQ.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.pairCap j ∈ H
    · simp [entryLocalFactorWithOutputs, hj, hcj]
    · simp [entryLocalFactorWithOutputs, known, hj, hcj, hm j (by simp [hj]), hl (D.pairNode j) (inr_mem_atQ.2 ⟨mt acted_leg.1 hj, rfl⟩)]
  · have hmj := hm j (by simp)
    by_cases hj : D.pairCap j ∈ H
    · simp [entryLocalFactorWithOutputs, known, hj, hmj, hc j (by simp [hj]), hl (D.pairNode j) (inr_mem_atQ.2 ⟨hj, rfl⟩)]
    · simp [entryLocalFactorWithOutputs, known, hj, hmj]

theorem val_entry_le (F : Flat) (y : V → E2) (H : Finset D.C) :
    F.val (at' (entry t V H) (D.actPlace y)) ≤
      ∑ b, HalfPerimeter (posQ D '' {q | Keeps H q ∧ nd D q = b}) * Real.log (Fintype.card t.Lb) +
        ∑ j, D.len j * Real.log (Fintype.card t.Dm) - ∑ j with D.pairCap j ∈ H,
          D.len j * (Real.log (Fintype.card t.Dm) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.res (entry_res t H) _).trans ?_
  rw [F.mul _ _ _ (kronecker_ne_zero₂ (net_ne_zero _ _) (net_ne_zero _ _)) (net_ne_zero _ _),
    F.mul _ _ _ (net_ne_zero _ _) (net_ne_zero _ _), val_net, val_net, val_net, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [actPlace_image_atQ]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.pairCap j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, intrinsicVolume_singleton_posQ, intrinsicVolume_pair_eq_len, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, intrinsicVolume_singleton_posQ, or_comm (a := _ = Sum.inr (Sum.inr j)),
      intrinsicVolume_pair_eq_len, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem val_entry_empty_le (F : Flat) (y : V → E2) :
    F.val (at' (entry t V ∅) (D.actPlace y)) ≤ ∑ b, t.idle b := by
  refine (val_entry_le t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sum_idle_eq_labels_add_pairs]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (intrinsicVolume_node_le hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem intrinsicVolume_keeps_le (i : D.C) :
    HalfPerimeter (posQ D '' {q | Keeps {i} q ∧ nd D q = D.capNode i}) ≤ HalfPerimeter (D.vert (D.capNode i)) - D.capγ i := by
  refine le_trans (firstIntrinsicVolume_mono ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (acted_singleton.2 h)⟩, rfl⟩
  · exact .inl ⟨D.kv j, ⟨hq.2, fun h => hq.1 (acted_singleton.2 ((hD.capOf_pairVertex_eq j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem val_entry_single_le (F : Flat) (y : V → E2) (i : D.C) :
    F.val (at' (entry t V {i}) (D.actPlace y)) ≤ ∑ b, t.idle b - t.slack i := by
  refine (val_entry_le t F y {i}).trans ?_
  have h : ∑ b, HalfPerimeter (posQ D '' {q | Keeps {i} q ∧ nd D q = b}) ≤ ∑ b, HalfPerimeter (D.vert b) - D.capγ i := by
    rw [← add_sum_erase _ _ (mem_univ (D.capNode i)), ← add_sum_erase _ _ (mem_univ (D.capNode i))]
    have := sum_le_sum (s := univ.erase (D.capNode i)) fun b _ =>
      intrinsicVolume_node_le (r := fun q => Keeps {i} q ∧ nd D q = b) hD fun _ h => h.2
    linarith [intrinsicVolume_keeps_le hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.Lb))
  simp only [mem_singleton, sum_idle_eq_labels_add_pairs, Tables.slack, ← sum_mul]
  linarith

end AbcFoundations.Tiling.NetworkSteps
