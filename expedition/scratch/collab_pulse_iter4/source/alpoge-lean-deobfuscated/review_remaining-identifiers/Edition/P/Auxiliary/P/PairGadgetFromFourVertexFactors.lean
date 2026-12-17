/- Reading edition
Builds HasPairGadget of size 1000*(x+2)^2*(s+1) from ReducedFourVertexData when
x' ≤ x and w ≤ s, pairing vertices via selector masks with explicit cut bounds.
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
variable [Val] {D i x x' w s : ℕ} {p : GadgetParams} {ι : Type}

def cyclicPairInputs (y : Bool × Bool × BlockCoordinate x' w → F) : Fin 4 → BlockCoordinate x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def pairVertexFactor (S : ReducedFourVertexData D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def pairAuxFactor (S : ReducedFourVertexData D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w →
    F) (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  cond b (indicator2 (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : ReducedFourVertexData D i p x' w s)

lemma pair_vertex_factor_bound [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × BlockCoordinate x' w → F} (hz : ∀ k,
        DependsOnOneCoord (z · k))
    (hy : ∀ k, DependsOnOneCoord (y · k)) : BoundedRepresentation D i ((2 * x' + 3) * s) fun u => pairVertexFactor S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), BoundedRepresentation D i s fun u : ι ⊕ BlockCoordinate (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.factor_bounded c v (fun _ => (hz _).reindex2 _) (fun _ => (hy _).reindex2 _) (fun _ => (hz _).reindex2 _) fun _ => .coord3 _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).sum2.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma pair_aux_factor_bound (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × BlockCoordinate x' w → F} (hz : ∀ k, DependsOnOneCoord (z · k)) (hy : ∀ k, DependsOnOneCoord (y · k)) :
    BoundedRepresentation D i ((2 * x' + 3) * s) fun u => pairAuxFactor S h b (z u) (y u) := by
  cases b
  · refine (S.aux_branch_bounded h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (BoundedRepresentation.of_indicator (circuit_indicator_eq hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sum_split_optional_bool_assignments {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → LaurentPoly) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma sum_pair_vertex_factors_eq_hat (c : Fin (x' + 1)) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ z, ∏ b, pairVertexFactor S c b z (fun q => y (b, q)) = hat S.P c (cyclicPairInputs y) := by
  rw [hat, ← sum_split_optional_bool_assignments]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, pairVertexFactor, pairVertexFactor, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [cyclicPairInputs, cond, Matrix.cons_val]
  ring

lemma sum_pair_aux_factors_eq_G (h : Bool) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ z, ∏ b, pairAuxFactor S h b z (fun q => y (b, q)) = S.G h (cyclicPairInputs y) := by
  simp only [Fintype.prod_bool, pairAuxFactor, cond, sum_indicator_eq_mul_right]
  rfl

lemma sum_swap_pairs {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → LaurentPoly) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma cut_weight_hat_pair_inputs (P : SplitVertexFamily x' w) (c : Fin (x' + 1)) : CutRankBound (fun q :
    Bool × Bool × BlockCoordinate x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (cyclicPairInputs y) := by
  refine ((cut_weight_sum_assignments fun θ => cut_weight_sum_assignments fun t₀ => cut_weight_sum_assignments fun t₁ =>
    (cut_weight_two_inputs_one_side (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (cut_weight_two_inputs_one_side (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_swap_pairs _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma cut_weight_cyclic_pair_inputs (G : (Fin 4 → BlockCoordinate x' w → F) → LaurentPoly) : CutRankBound (fun q :
    Bool × Bool × BlockCoordinate x' w => q.2.1) (2 * (x' * w))
    fun y => G (cyclicPairInputs y) :=
  (cut_weight_substitute_one_side (fun q : Bool × BlockCoordinate x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cut_weight_two_inputs_one_side (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def pairSelector : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => selectorMask none (e c)) fun h => selectorMask (some h) e'
lemma weight_pair_selector_vertex (c) : wt (pairSelector e e' (.inl c)) = 2 * c + 1 := by
  simp [pairSelector, weight_selector_mask none (e c).injective, selector_weight_none]
lemma pair_selector_injective : (pairSelector e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (weight_pair_selector_vertex e e' c).symm.trans ((congrArg wt k).trans (weight_pair_selector_vertex e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases selector_state_eq_of_mask_eq k
  · cases selector_state_eq_of_mask_eq k
  · cases selector_state_eq_of_mask_eq k; rfl

def pairFactor (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  indicator2 (SupportedOnSelector a θ) * sumOverMaskFiber (pairSelector e e') a
    (Sum.elim (fun c => pairVertexFactor S c b (restrictSelectorSlots (e c) θ) y) fun h =>
        pairAuxFactor S h b (restrictSelectorSlots e' θ) y)

lemma sum_pair_factors_eq_branch (m) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ θ, ∏ b, pairFactor S e e' b (pairSelector e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (cyclicPairInputs y)) (S.G · (cyclicPairInputs y)) := by
  simp only [pairFactor, sumOverMaskFiber_at_injective_mask (pair_selector_injective e e'), prod_mul_distrib,
      prod_boolIndicator, forall_const]
  rcases m with c | h
  · exact (sum_supported_selector_assignments none (e c).injective fun z => ∏ b, pairVertexFactor S c b z fun q =>
      y (b, q)).trans (sum_pair_vertex_factors_eq_hat ..)
  · exact (sum_supported_selector_assignments (some h) e'.injective fun z => ∏ b, pairAuxFactor S h b z fun q =>
      y (b, q)).trans (sum_pair_aux_factors_eq_G ..)

lemma pair_factor_ne_zero_conditions {b a θ y} (h : pairFactor S e e' b a θ y ≠ 0) : SupportedOnSelector a θ ∧
    ∃ m, a = pairSelector e e' m :=
  ⟨of_indicator_ne_zero (left_ne_zero_of_mul h), mem_range_of_sumOverMaskFiber_ne_zero (right_ne_zero_of_mul h)⟩
lemma mem_selector_range_of_pair_sum_ne {a} {y : Bool × Bool × BlockCoordinate x' w → F}
    (h : ∑ θ, ∏ b, pairFactor S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = pairSelector e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (pair_factor_ne_zero_conditions S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem has_pair_gadget_of_vertex_data (hx : x' ≤ x) (hs : w ≤ s) : HasPairGadget D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have hBoundForAllB : ∀ b, BoundedRepresentation D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => pairFactor S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((selector_support_indicator_bound (fun _ => .coord3 _) fun _ =>
        .coord3 _).mul (sumOverMaskFiber_bounded_representation (s := (2 * x' + 3) * s) (fun _ => .coord3 _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [pair_vertex_factor_bound S hs c b (fun _ => .coord3 _) fun _ => .coord3 _,
        pair_aux_factor_bound S hs h b (fun _ => .coord3 _) fun _ => .coord3 _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (hBoundForAllB b).1, fun b => (hBoundForAllB b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := pair_factor_ne_zero_conditions S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(selector_weight_none _).trans_le zero_le_one, (selector_weight_some ..).le]
  · have := S.splitGadget (cyclicPairInputs y)
    convert this using 1
    · simp [cyclicPairInputs, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_sum_over_masks (pair_selector_injective e e') fun a h => mem_selector_range_of_pair_sum_ne S e e'
          (right_ne_zero_of_mul h)]
      simp only [sum_pair_factors_eq_branch, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [pairSelector, Sum.elim_inl, Sum.elim_inr, selector_mask_code_iff, sum_selector_indicators_eq_elim]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = pairSelector e e' m
    swap
    · exact CutRankBound.zeroTensor.congr fun y => by_contra fun k => q (mem_selector_range_of_pair_sum_ne S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cut_weight_hat_pair_inputs S.P c).mono (le_of_eq ?_)).congr fun y => sum_pair_factors_eq_branch ..
      rw [weight_pair_selector_vertex, show selectorWeight (pairSelector e e' (.inl c)) = 0 from selector_weight_none _]
      push_cast; ring
    · refine ((cut_weight_cyclic_pair_inputs (S.G h)).mono ?_).congr fun y => sum_pair_factors_eq_branch ..
      have h1 : selectorWeight (pairSelector e e' (.inr h)) = 1 := selector_weight_some ..
      have h2 : wt (pairSelector e e' (.inr h)) = _ := weight_selector_mask _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, selector_weight_some, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
