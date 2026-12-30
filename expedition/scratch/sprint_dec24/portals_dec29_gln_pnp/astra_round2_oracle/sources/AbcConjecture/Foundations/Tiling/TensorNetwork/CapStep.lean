module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.EntryValues

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : CapData B} (t : Tables D Z W) (T : Fam B Z W V X) (T₀ : Fam B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def capStepLocalFactor (ι : Z₀) :
    ∀ p, Hid Z₀ W₀ X X₀ t → legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p → ℚ :=
  networkLocalFactor t (Holds (insert i H)) (Acted (insert i H)) fun q z => if partyCap D q = some i then ι else z (nd D q)

def image : (∀ p, legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p) → ℚ :=
  hs (fun h : Hid Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => capStepLocalFactor t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def wrong (ι : Z₀) : (∀ p, legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p) → ℚ :=
  hs (wt t T T₀ (drop s (D.capNode i) ι)) (capStepLocalFactor t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem wt_drop (b : B) (ι : Z₀) (h : Hid Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = ind (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (ind (_ ≠ ι)), ← ind_and]
  congr 1
  refine ind_congr ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem holds_insert {H : Finset D.C} {i : D.C} {q : Q D} :
    Holds (insert i H) q ↔ partyCap D q = some i ∨ Holds H q := by
  rw [Holds, Holds, acted_insert, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem capStepLocalFactor_of_ne (ι : Z₀) {q : Q D} (hq : partyCap D q ≠ some i) (h : Hid Z₀ W₀ X X₀ t) (x : NodeLetters Z₀ W₀ t) :
    capStepLocalFactor t H i ι (.inr q) h x = networkLocalFactor t (Holds H) (Acted H) (fun q z => z (nd D q)) (.inr q) h x := by
  simp only [capStepLocalFactor, networkLocalFactor, holds_insert, acted_insert, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem capStepLocalFactor_of_eq (ι : Z₀) {q : Q D} (hq : partyCap D q = some i) (h : Hid Z₀ W₀ X X₀ t) (x : NodeLetters Z₀ W₀ t) :
    capStepLocalFactor t H i ι (.inr q) h x = ind (q.isLeft → x.1.2 = h.1.2.2 (nd D q)) * ind (x.1.1 = ι) *
      (post t q (known t q (h.2 ι)) x.2.2 * ind (∀ ι', ι' ≠ ι → x.2.1 ι' = known t q (h.2 ι'))) := by
  simp only [capStepLocalFactor, networkLocalFactor, gen, slots, holds_insert, acted_insert, hq, true_or, ite_true, slot_pos t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem image_eq : image t T T₀ s H i = networkTensor t T T₀ s (insert i H) + ∑ ι, wrong t T T₀ s H i ι := by
  funext x
  simp only [image, networkTensor, wrong, hs, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, wt_drop]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, networkLocalFactor t (Holds (insert i H)) (Acted (insert i H)) (fun q z => z (nd D q)) p h (x p) =
      capStepLocalFactor t H i (h.1.2.1 (D.capNode i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : partyCap D q = some i <;> simp only [capStepLocalFactor, networkLocalFactor, hq, ite_true, ite_false]
      rw [node_eq_capNode_of_cap hD hq]
  simp only [right]
  rw [← sum_ind_mul' (h.1.2.1 (D.capNode i)) fun ι => wt t T T₀ s h * ∏ p, capStepLocalFactor t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.capNode i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem networkLocalFactor_of_cap {q : Q D} (hq : partyCap D q = some i) (h : Hid Z₀ W₀ X X₀ t) (x : NodeLetters Z₀ W₀ t) :
    networkLocalFactor t (Holds H) (Acted H) (fun q z => z (nd D q)) (.inr q) h x =
      ind (q.isLeft → x.1.2 = h.1.2.2 (nd D q)) * ind (x.2.1 = fun ι => known t q (h.2 ι)) := by
  simp only [networkLocalFactor, gen, slots_neg t (not_acted_of_cap hi hq), not_holds_of_cap hD hi hq, IsEmpty.forall_iff,
    ind_true, mul_one]

theorem image_res [Nonempty Z₀] :
    Res (image t T T₀ s H i) (kr (networkTensor t T T₀ s H) (label Z₀ (atQ V fun q => partyCap D q = some i))) := by
  rw [networkTensor, label, kronecker_hiddenSum]
  refine res_hs (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.subst' (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [capStepLocalFactor, networkLocalFactor]
  by_cases hq : partyCap D q = some i
  · refine Loc.sum (fun (x : NodeLetters Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [capStepLocalFactor_of_eq t H i _ hq, networkLocalFactor_of_cap t hD hi hq, Equiv.refl_apply, inr_mem_atQ, hq,
      forall_true_left, ind_update_eq]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_ind_mul (known t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.subst' (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [capStepLocalFactor_of_ne t H i _ hq, hq]

theorem wrong_res (ι : Z₀) : Res (kr (wrong t T T₀ s H i ι) (entry t V ∅))
    (kr (entry t V {i}) (networkTensor t T T₀ (drop s (D.capNode i) ι) H)) := by
  rw [wrong, entry, entry, networkTensor, kronecker_hiddenSum, kronecker_hiddenSum]
  refine res_hs (hiddenSwapEquiv t fun _ => only (D.capNode i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, wt_drop, wt_drop]
    by_cases e : h.1.1.2.1 (D.capNode i) = ι
    · simp [hiddenSwapEquiv, e]
    have key : ∀ b, ¬only (D.capNode i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, hiddenSwapEquiv, swp, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.subst' (fun x => (x.2, x.1)) fun h _ x => by simp [capStepLocalFactor, networkLocalFactor, entryLocalFactor, hiddenSwapEquiv]
  by_cases hb : nd D q = D.capNode i
  · refine Loc.subst (fun x : NodeLetters Z₀ W₀ t × IdleEntryLetters t × Out t => ind (partyCap D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.capNode i) ι (nd D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (nd D q) ≠ ι := by
      rw [mul_one, wt_drop] at hh
      exact hb ▸ of_ind_ne_zero (left_ne_zero_of_mul hh)
    by_cases hq : partyCap D q = some i
    · simp only [capStepLocalFactor_of_eq t H i _ hq, networkLocalFactor_of_cap t hD hi hq, entryLocalFactor, Sum.elim_inr, hiddenSwapEquiv, Equiv.coe_fn_mk,
        known_swap_fst, known_swap_snd_of_some t _ _ q hc, hc, slot_neg t (not_acted_empty q),
        slot_pos t (acted_singleton.2 hq), ind_update_eq_update, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [capStepLocalFactor_of_ne t H i _ hq, networkLocalFactor, gen, entryLocalFactor, Sum.elim_inr, hiddenSwapEquiv, Equiv.coe_fn_mk,
        known_swap_fst, known_swap_snd_of_some t _ _ q hc, hc, slot_neg t (not_acted_empty q),
        slot_neg t (mt acted_singleton.1 hq), hq, IsEmpty.forall_iff, ind_true, one_mul, Option.elim_some]
      rw [mul_left_comm, slots_update t _ q hz fun ι => known t q (h.1.2 ι), mul_assoc]
  · have hq : partyCap D q ≠ some i := mt (node_eq_capNode_of_cap hD) hb
    have hc : only (D.capNode i) ι (nd D q) = none := ite_eq_right hb
    refine Loc.subst' (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [capStepLocalFactor_of_ne t H i _ hq, networkLocalFactor, entryLocalFactor, Sum.elim_inr, hiddenSwapEquiv, Equiv.coe_fn_mk,
      known_swap_fst, known_swap_snd_of_none t _ _ q hc, hc, slot_neg t (not_acted_empty q),
      slot_neg t (mt acted_singleton.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → E2) {U : ℝ}
  (hU : ∀ s, networkTensor t T T₀ s H ≠ 0 → F.val (at' (networkTensor t T T₀ s H) (D.actPlace y)) ≤ U)
include hU

theorem val_image_le [Nonempty Z₀] (h0 : image t T T₀ s H i ≠ 0) :
    F.val (at' (image t T T₀ s H i) (D.actPlace y)) ≤
      U + HalfPerimeter (D.pos '' {a | D.capOf a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := image_res t T T₀ s hD hi
  have hN : networkTensor t T T₀ s H ≠ 0 := fun h => hres.ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.res hres _).trans ((F.mul_le ..).trans (add_le_add (hU s hN) ?_))
  rw [val_label, actPlace_image_atQ]
  exact mul_le_mul_of_nonneg_right (intrinsicVolume_cap_le hD i) (Real.log_natCast_nonneg _)

theorem val_wrong_le (ι : Z₀) (h0 : wrong t T T₀ s H i ι ≠ 0) :
    F.val (at' (wrong t T T₀ s H i ι) (D.actPlace y)) ≤ U - t.slack i := by
  have hres := wrong_res t T T₀ s hD hi ι
  have hN : networkTensor t T T₀ (drop s (D.capNode i) ι) H ≠ 0 := fun h =>
    hres.ne_zero (kronecker_ne_zero₂ h0 (entry_empty_ne_zero t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.res hres (D.actPlace y)).trans (F.mul_le ..)
  rw [F.mul _ _ _ h0 (entry_empty_ne_zero t)] at h
  linarith [hU _ hN, le_val_entry_empty t F y, val_entry_single_le t hD F y i]

theorem val_step [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.V1 (D.actPlace y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.slack i) (h0 : networkTensor t T T₀ s (insert i H) ≠ 0) :
    F.val (at' (networkTensor t T T₀ s (insert i H)) (D.actPlace y)) ≤
      U + HalfPerimeter (D.pos '' {a | D.capOf a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.actPlace y) ≤ G := (F.g_le_V1 _).trans hG
  have hlog := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG2 : 0 ≤ G * Real.log 2 := mul_nonneg ((F.g_nonneg _).trans hg) hlog2.le
  have hV : 0 ≤ HalfPerimeter (D.pos '' {a | D.capOf a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (firstIntrinsicVolume_nonneg (Set.toFinite _).isBounded) hlog
  set R := (-1 : ℚ) • ∑ ι, wrong t T T₀ s H i ι with hR
  have hsum : networkTensor t T T₀ s (insert i H) = image t T T₀ s H i + R := by
    rw [image_eq t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have hRval : R ≠ 0 → F.val (at' R (D.actPlace y)) ≤ U := fun h => by
    have := F.sum_le _ (D.actPlace y) (val_wrong_le t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg hlog]
  rw [hsum] at h0 ⊢
  by_cases hI : image t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [hRval h0]
  have hSimplexConeIntegral := val_image_le t T T₀ s hD hi F y hU hI
  by_cases hR0 : R = 0
  · rw [hR0, add_zero]
    linarith
  have hunit : F.val (at' (unitOn (A := Bool) univ) (D.actPlace y)) ≤ G * Real.log 2 := (div_le_iff₀ hlog2).1 hg
  exact (F.add _ _ _ hI hR0 h0).trans (add_le_add (max_le hSimplexConeIntegral (by linarith [hRval hR0])) hunit)

end AbcFoundations.Tiling.NetworkSteps
