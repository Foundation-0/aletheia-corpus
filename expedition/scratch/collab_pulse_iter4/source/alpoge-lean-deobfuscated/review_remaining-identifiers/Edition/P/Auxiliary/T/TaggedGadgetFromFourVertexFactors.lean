/- Reading edition
Given ReducedFourVertexData with w ≤ s, encodes vertex and auxiliary branches by
an injective selector mask to build HasTaggedGadget of size 1000*(x+2)^2*(s+1).
-/

module

public import P.Auxiliary.S.SelectorMasksAndCutWeightBounds
public import P.Auxiliary.F.FourVertexFactorSupportReduction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : GadgetParams} {ι : Type}

def interleaveTaggedInputs (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : Fin 4 → BlockCoordinate x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def taggedVertexFactor (S : ReducedFourVertexData D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w →
    F) (y : BlockCoordinate x w → F)
    (f₁ : BlockCoordinate c w → F) (t₁ : BlockCoordinate (x + 1 - c) w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def taggedAuxFactor (S : ReducedFourVertexData D i p x w s) (h b : Bool) (z y : BlockCoordinate x w →
    F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  cond b (indicator2 (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : ReducedFourVertexData D i p x w s)

lemma tagged_vertex_factor_bound [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → BlockCoordinate x w → F} {f₁ : (ι → F) → BlockCoordinate c w → F} {t₁ : (ι → F) → BlockCoordinate (x + 1 - c) w → F}
    {t : (ι → F) → Bool × BlockCoordinate x w → F} (hθ : ∀ k, DependsOnOneCoord (θ · k)) (hy : ∀ k,
        DependsOnOneCoord (y · k)) (hf : ∀ k, DependsOnOneCoord (f₁ · k))
    (ht₁ : ∀ k, DependsOnOneCoord (t₁ · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i ((x + 4) * s) fun u => taggedVertexFactor S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.factor_bounded c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ BlockCoordinate c w) ⊕ BlockCoordinate (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : BlockCoordinate c w, DependsOnOneCoord fun u : κ → F => u (.inl (.inr q)) := fun _ => .coord3 _
  have v1 : ∀ q : BlockCoordinate (x + 1 - c) w, DependsOnOneCoord fun u : κ → F => u (.inr q) := fun _ => .coord3 _
  refine (((S.factor_bounded c 0 (fun k => (hθ ((), k)).reindex2 r) (fun k => (hy k).reindex2 r) v0 v1).mul
    (S.factor_bounded c 1 (fun k => (hθ ((), k)).reindex2 r) (fun k => (ht (false, k)).reindex2 r) v0 fun k => (ht₁ k).reindex2 r)).mul
    (S.factor_bounded c 3 (fun k => (hθ ((), k)).reindex2 r) (fun k => (ht (true, k)).reindex2 r) (fun k => (hf k).reindex2 r)
      v1)).sum2.sum2.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma tagged_aux_factor_bound (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → BlockCoordinate x w → F} {t : (ι →
    F) → Bool × BlockCoordinate x w → F}
    (hz : ∀ k, DependsOnOneCoord (z · k)) (hy : ∀ k, DependsOnOneCoord (y · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i ((x + 4) * s) fun u => taggedAuxFactor S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.aux_branch_bounded h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (BoundedRepresentation.of_indicator (circuit_indicator_eq hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_tagged_vertex_factors_eq_hat (c : Fin (x + 1)) (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, taggedVertexFactor S c b θ (y b) f₁ t₁ t = hat S.P c (interleaveTaggedInputs y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, taggedVertexFactor, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_tagged_aux_factors_eq_G (h : Bool) (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) :
    ∑ z, ∏ b, taggedAuxFactor S h b z (y b) t = S.G h (interleaveTaggedInputs y t) := by
  simp only [Fintype.prod_bool, taggedAuxFactor, cond, sum_indicator_eq_mul_right]
  rfl

def slotSize (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def slotMask (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := indicator2 (slotSize c q.1 = q.2)
def SupportedOnSlots (m : Bool × Fin (x + 2) → F) (σ : TaggedSlotIndex x w → F) : Prop := ∀ q : TaggedSlotIndex x w,
    m (q.1, q.2.1) = 0 → σ q = 0
def frontSlot (c : Fin (x + 1)) (q : BlockCoordinate c w) : TaggedSlotIndex x w := (true, ⟨slotSize c true, q⟩)
def tailSlot (c : Fin (x + 1)) (q : BlockCoordinate (x + 1 - c) w) : TaggedSlotIndex x w := (false, ⟨slotSize c false, q⟩)

lemma sum_consistent_slots_eq_sum_blocks (c : Fin (x + 1)) (H : (BlockCoordinate c w → F) →
    (BlockCoordinate (x + 1 - c) w → F) → LaurentPoly) :
    ∑ σ : TaggedSlotIndex x w → F, indicator2 (SupportedOnSlots (slotMask c) σ) * H (fun q => σ (frontSlot c q)) (fun q =>
        σ (tailSlot c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (frontSlot c) (tailSlot c) : _ → TaggedSlotIndex x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_indicator_injective_extend 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_sum_type_fun] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (bool_indicator_congr (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (bool_indicator_eq_zero_iff.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma sum_zero_slot_mask (r : LaurentPoly) : ∑ σ : TaggedSlotIndex x w → F, indicator2 (SupportedOnSlots 0 σ) * r = r := by
  simp only [SupportedOnSlots, Pi.zero_apply, forall_const, ← funext_iff, sum_indicator_eq_mul_right]
lemma card_tagged_slot_index_le2 : card (TaggedSlotIndex x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def taggedSelector : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (selectorMask none fun _ : Unit => Fin.last x) (slotMask c))
    fun h => Sum.elim (selectorMask (some h) Fin.castSucc) 0
lemma sum_elim_eq_components {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma tagged_selector_injective : (taggedSelector (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := bool_indicator_eq_one_iff.1 ((congrFun (sum_elim_eq_components k).2 (true,
      slotSize c true)).symm.trans (bool_indicator_of_true rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases selector_state_eq_of_mask_eq (sum_elim_eq_components k).1
  · cases selector_state_eq_of_mask_eq (sum_elim_eq_components k).1
  · cases selector_state_eq_of_mask_eq (sum_elim_eq_components k).1; rfl

def taggedFactor (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : BlockCoordinate x w → F) (σ : TaggedSlotIndex x w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  indicator2 (SupportedOnSelector (fun j => u (.inl j)) θ) * indicator2 (SupportedOnSlots (fun j =>
      u (.inr j)) σ) * sumOverMaskFiber taggedSelector u
    (Sum.elim (fun c => taggedVertexFactor S c b (restrictSelectorSlots (fun _ => Fin.last x) θ) y (fun q =>
        σ (frontSlot c q)) (fun q => σ (tailSlot c q)) t)
      fun h => taggedAuxFactor S h b (restrictSelectorSlots Fin.castSucc θ) y t)

lemma tagged_factor_ne_zero_conditions {b u θ y σ t} (h : taggedFactor S b u θ y σ t ≠ 0) :
    SupportedOnSelector (fun j => u (.inl j)) θ ∧ SupportedOnSlots (fun j => u (.inr j)) σ ∧ ∃ m, u = taggedSelector m :=
  ⟨of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)), of_indicator_ne_zero (right_ne_zero_of_mul
      (left_ne_zero_of_mul h)),
    mem_range_of_sumOverMaskFiber_ne_zero (right_ne_zero_of_mul h)⟩

variable (y : Bool → BlockCoordinate x w → F) (σ : Bool → TaggedSlotIndex x w → F) (t : Bool × BlockCoordinate x w → F)
lemma sum_tagged_factor_vertex_branch (c) : ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inl c)) θ (y b) (σ b) t =
    (∏ b, indicator2 (SupportedOnSlots (slotMask c) (σ b))) *
      ∑ θ, ∏ b, taggedVertexFactor S c b θ (y b) (fun q => σ b (frontSlot c q)) (fun q => σ b (tailSlot c q)) t := by
  rw [← sum_supported_selector_assignments (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [taggedFactor, sumOverMaskFiber_at_injective_mask tagged_selector_injective, prod_mul_distrib,
      prod_boolIndicator (X := Bool) fun _ => SupportedOnSelector _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_tagged_factor_aux_branch (h) : ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inr h)) θ (y b) (σ b) t =
    (∏ b, indicator2 (SupportedOnSlots 0 (σ b))) * S.G h (interleaveTaggedInputs y t) := by
  rw [← sum_tagged_aux_factors_eq_G, ← sum_supported_selector_assignments (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [taggedFactor, sumOverMaskFiber_at_injective_mask tagged_selector_injective, prod_mul_distrib,
      prod_boolIndicator (X := Bool) fun _ => SupportedOnSelector _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma sum_tagged_factors_eq_branch (m) : ∑ θ, ∑ σ, ∏ b, taggedFactor S b (taggedSelector m) θ (y b) σ t =
    m.elim (hat S.P · (interleaveTaggedInputs y t)) (S.G · (interleaveTaggedInputs y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_tagged_factor_vertex_branch S y (fun _ => _), prod_boolIndicator, forall_const]
    rw [sum_consistent_slots_eq_sum_blocks c fun f₁ t₁ => ∑ θ, ∏ b, taggedVertexFactor S c b θ (y b) f₁ t₁ t,
        Sum.elim_inl, ← sum_tagged_vertex_factors_eq_hat]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_tagged_factor_aux_branch S y (fun _ => _), prod_boolIndicator, forall_const, sum_zero_slot_mask, Sum.elim_inr]

abbrev taggedCutSide (x w : ℕ) (h : Bool) : Bool × (BlockCoordinate x w ⊕ TaggedSlotIndex x w) ⊕ Bool × BlockCoordinate x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cut_weight_slot_support_zero (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutRankBound (taggedCutSide x w h) 0 fun Y => ∏ b, indicator2 (SupportedOnSlots m fun q => Y (.inl (b, .inr q))) :=
  ((CutRankBound.finProd fun b => CutRankBound.finProd fun q : TaggedSlotIndex x w =>
      cut_weight_one_side (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => indicator2 (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_boolIndicator,
        SupportedOnSlots]

lemma cut_weight_tagged_vertex_sum (h : Bool) (c : Fin (x + 1)) : CutRankBound (taggedCutSide x w h) ((x +
    1 - slotSize c h) * w + w) fun Y =>
    ∑ θ, ∏ b, taggedVertexFactor S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (frontSlot c q))))
      (fun q => Y (.inl (b, .inr (tailSlot c q)))) fun q => Y (.inr q) := by
  refine (cut_weight_sum_assignments (b := (x + 1 - slotSize c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have hThreeInputCut := cut_weight_three_inputs_one_side (sd := taggedCutSide x w h) (fun q => .inl (true,
      .inl q)) (fun q => .inl (true, .inr (frontSlot c q)))
    (fun q => .inl (true, .inr (tailSlot c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have hFalseTwoInputCut := fun f₀ => cut_weight_two_inputs_one_side (sd := taggedCutSide x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (tailSlot c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have hFalseThreeInputCut := fun f₀ => cut_weight_three_inputs_one_side (sd := taggedCutSide x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (frontSlot c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((hThreeInputCut.mul (cut_weight_sum_assignments fun f₀ =>
        (hFalseTwoInputCut f₀).mul (hFalseThreeInputCut f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [slotSize, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have hTrueTwoInputCut := fun t₀ => cut_weight_two_inputs_one_side (sd := taggedCutSide x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (frontSlot c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have hTrueThreeInputCut := fun t₀ => cut_weight_three_inputs_one_side (sd := taggedCutSide x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (tailSlot c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((hThreeInputCut.mul (cut_weight_sum_assignments fun t₀ => (hTrueThreeInputCut t₀).mul
        (hTrueTwoInputCut t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [slotSize, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma cut_weight_interleaved_inputs (h : Bool) (G : (Fin 4 → BlockCoordinate x w → F) → LaurentPoly) :
    CutRankBound (taggedCutSide x w h) (x * w) fun Y =>
    G (interleaveTaggedInputs (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (BlockCoordinate x w → F) → (Bool × BlockCoordinate x w → F) → (BlockCoordinate x w → F) → LaurentPoly) =>
    (cut_weight_substitute_one_side (sd := taggedCutSide x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cut_weight_two_inputs_one_side (fun q : Bool × BlockCoordinate x w => .inl (q.1, .inl q.2)) (fun q =>
          .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma tagged_factor_bound [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → BlockCoordinate x w → F} {σ : (ι → F) → TaggedSlotIndex x w → F}
    {t : (ι → F) → Bool × BlockCoordinate x w → F} (hu : ∀ k, DependsOnOneCoord (u · k)) (hθ : ∀ k,
        DependsOnOneCoord (θ · k)) (hy : ∀ k, DependsOnOneCoord (y · k))
    (hσ : ∀ k, DependsOnOneCoord (σ · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => taggedFactor S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((selector_support_indicator_bound (fun j => hu (.inl j)) hθ).mul (BoundedRepresentation.of_indicator
      (indicator_forall fun q : TaggedSlotIndex x w =>
    atom_relation (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (sumOverMaskFiber_bounded_representation (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [tagged_vertex_factor_bound S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      tagged_aux_factor_bound S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_tagged_slot_index_le2 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (TaggedSlotIndex x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma slot_mask_weight_le_one (c : Fin (x + 1)) (h : Bool) : wt (fun c' => slotMask c (h, c')) ≤ 1 := by
  simp [wt, slotMask, bool_indicator_eq_one_iff, filter_eq]

private lemma tagged_vertex_factor_true {c θ y f₁ t₁ t} :
    taggedVertexFactor S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma tagged_aux_factor_true {h z y t} : taggedAuxFactor S h true z y t = indicator2 (z = y) := (rfl)
private lemma tagged_factor_true_independent {u θ y σ t t'} : taggedFactor S true u θ y σ t = taggedFactor S true u θ y σ t' := by
  simp only [taggedFactor, tagged_vertex_factor_true, tagged_aux_factor_true]

include S in
theorem has_tagged_gadget_of_vertex_data (hs : w ≤ s) : HasTaggedGadget D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have hFactorBound := fun b => tagged_factor_bound S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .coord3 _) (fun _ => .coord3 _)
    (fun _ => .coord3 _) (fun _ => .coord3 _) fun _ => .coord3 _
  refine ⟨_, fun b => (hFactorBound b).1, fun b => (hFactorBound b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact tagged_factor_true_independent S
  · obtain ⟨h1, h2, n, e⟩ := tagged_factor_ne_zero_conditions S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_eq_components e
    · simp [slot_mask_weight_le_one, selector_weight_none, weight_selector_mask none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [weight_selector_mask _ (Fin.castSucc_injective x), selector_weight_some]
  · have := S.splitGadget (interleaveTaggedInputs y t)
    convert this using 1
    · simp [interleaveTaggedInputs, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_sum_type_fun fun u => indicator2 (IsSelectorCode (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, taggedFactor S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_sum_over_masks tagged_selector_injective fun u h => ?_]
      · simp only [sum_tagged_factors_eq_branch, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [taggedSelector, Sum.elim_inl, Sum.elim_inr, selector_mask_code_iff, sum_selector_indicators_eq_elim]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (tagged_factor_ne_zero_conditions S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = taggedSelector n
    swap
    · refine CutRankBound.zeroTensor.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (tagged_factor_ne_zero_conditions S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := sum_elim_eq_components e
    · refine (((cut_weight_slot_support_zero h _).mul (cut_weight_tagged_vertex_sum S h c)).mono (le_of_eq ?_)).congr fun Y =>
        sum_tagged_factor_vertex_branch S ..
      simp only [slotMask, bool_indicator_eq_one_iff, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cut_weight_slot_support_zero h _).mul (cut_weight_interleaved_inputs h (S.G h'))).mono ?_).congr fun Y =>
        sum_tagged_factor_aux_branch S ..
      simp

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
