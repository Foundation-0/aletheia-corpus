module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.Masks
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.ExactLengthCrossing

@[expose] public section

namespace AbcFoundations.Diagonal.RemovalExchange
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : UseSizes} {ι : Type}

def exchangeCrossingWords (y : Bool × Bool × Ln x' w → F) : Fin 4 → Ln x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def swapLight (S : ExactLengthCrossingData D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × Ln x' w → F) : WeightRing :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def swapHeavy (S : ExactLengthCrossingData D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × Ln x' w → F) : WeightRing :=
  cond b (ind (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : ExactLengthCrossingData D i p x' w s)

lemma gn_swapLight [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × Ln x' w → F} (hz : ∀ k, Lit (z · k))
    (hy : ∀ k, Lit (y · k)) : IsNormBoundedNet D i ((2 * x' + 3) * s) fun u => swapLight S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), IsNormBoundedNet D i s fun u : ι ⊕ Ln (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.netP c v (fun _ => (hz _).ren _) (fun _ => (hy _).ren _) (fun _ => (hz _).ren _) fun _ => .var _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).sum.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma gn_swapHeavy (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × Ln x' w → F} (hz : ∀ k, Lit (z · k)) (hy : ∀ k, Lit (y · k)) :
    IsNormBoundedNet D i ((2 * x' + 3) * s) fun u => swapHeavy S h b (z u) (y u) := by
  cases b
  · refine (S.gnG h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (IsNormBoundedNet.test (isPlainNet_eq hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sum_three {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → WeightRing) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma swapLight_sum (c : Fin (x' + 1)) (y : Bool × Bool × Ln x' w → F) :
    ∑ z, ∏ b, swapLight S c b z (fun q => y (b, q)) = hat S.P c (exchangeCrossingWords y) := by
  rw [hat, ← sum_three]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, swapLight, swapLight, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [exchangeCrossingWords, cond, Matrix.cons_val]
  ring

lemma swapHeavy_sum (h : Bool) (y : Bool × Bool × Ln x' w → F) :
    ∑ z, ∏ b, swapHeavy S h b z (fun q => y (b, q)) = S.G h (exchangeCrossingWords y) := by
  simp only [Fintype.prod_bool, swapHeavy, cond, sum_ind']
  rfl

lemma sum_comm_pairs {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → WeightRing) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma cut_hat (P : Tabs x' w) (c : Fin (x' + 1)) : Cut (fun q : Bool × Bool × Ln x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (exchangeCrossingWords y) := by
  refine ((cut_words fun θ => cut_words fun t₀ => cut_words fun t₁ =>
    (cut_read₂ (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (cut_read₂ (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_comm_pairs _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma cut_exchangeCrossingWords (G : (Fin 4 → Ln x' w → F) → WeightRing) : Cut (fun q : Bool × Bool × Ln x' w => q.2.1) (2 * (x' * w))
    fun y => G (exchangeCrossingWords y) :=
  (cut_send (fun q : Bool × Ln x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cut_read₂ (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def swapMask : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => mask none (e c)) fun h => mask (some h) e'
lemma wt_swapLight (c) : wt (swapMask e e' (.inl c)) = 2 * c + 1 := by
  simp [swapMask, wt_mask none (e c).injective, hv_mask_none]
lemma swapMask_inj : (swapMask e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (wt_swapLight e e' c).symm.trans ((congrArg wt k).trans (wt_swapLight e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases mask_state k
  · cases mask_state k
  · cases mask_state k; rfl

def swapHost (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × Ln x' w → F) : WeightRing :=
  ind (AuxiliaryVanishing a θ) * pick (swapMask e e') a
    (Sum.elim (fun c => swapLight S c b (restrictedAuxiliaryPart (e c) θ) y) fun h => swapHeavy S h b (restrictedAuxiliaryPart e' θ) y)

lemma swapHost_sum (m) (y : Bool × Bool × Ln x' w → F) :
    ∑ θ, ∏ b, swapHost S e e' b (swapMask e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (exchangeCrossingWords y)) (S.G · (exchangeCrossingWords y)) := by
  simp only [swapHost, pick_at (swapMask_inj e e'), prod_mul_distrib, prod_ind, forall_const]
  rcases m with c | h
  · exact (sum_ind_auxiliaryVanishing_mul_eq none (e c).injective fun z => ∏ b, swapLight S c b z fun q => y (b, q)).trans (swapLight_sum ..)
  · exact (sum_ind_auxiliaryVanishing_mul_eq (some h) e'.injective fun z => ∏ b, swapHeavy S h b z fun q => y (b, q)).trans (swapHeavy_sum ..)

lemma swapHost_ne {b a θ y} (h : swapHost S e e' b a θ y ≠ 0) : AuxiliaryVanishing a θ ∧ ∃ m, a = swapMask e e' m :=
  ⟨ind_ne (left_ne_zero_of_mul h), pick_ne (right_ne_zero_of_mul h)⟩
lemma swapHost_sum_ne {a} {y : Bool × Bool × Ln x' w → F}
    (h : ∑ θ, ∏ b, swapHost S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = swapMask e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (swapHost_ne S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem swap_of_sq (hx : x' ≤ x) (hs : w ≤ s) : Swap D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have net : ∀ b, IsNormBoundedNet D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => swapHost S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((isNormBoundedNet_ind_auxiliaryVanishing (fun _ => .var _) fun _ => .var _).mul (gadgetNet_pick (s := (2 * x' + 3) * s) (fun _ => .var _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [gn_swapLight S hs c b (fun _ => .var _) fun _ => .var _,
        gn_swapHeavy S hs h b (fun _ => .var _) fun _ => .var _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (net b).1, fun b => (net b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := swapHost_ne S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(hv_mask_none _).trans_le zero_le_one, (hv_mask_some ..).le]
  · have := S.tri (exchangeCrossingWords y)
    convert this using 1
    · simp [exchangeCrossingWords, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_masks (swapMask_inj e e') fun a h => swapHost_sum_ne S e e' (right_ne_zero_of_mul h)]
      simp only [swapHost_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [swapMask, Sum.elim_inl, Sum.elim_inr, stOf_mask, sum_state]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = swapMask e e' m
    swap
    · exact Cut.zero.congr fun y => by_contra fun k => q (swapHost_sum_ne S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cut_hat S.P c).mono (le_of_eq ?_)).congr fun y => swapHost_sum ..
      rw [wt_swapLight, show hv (swapMask e e' (.inl c)) = 0 from hv_mask_none _]
      push_cast; ring
    · refine ((cut_exchangeCrossingWords (S.G h)).mono ?_).congr fun y => swapHost_sum ..
      have h1 : hv (swapMask e e' (.inr h)) = 1 := hv_mask_some ..
      have h2 : wt (swapMask e e' (.inr h)) = _ := wt_mask _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, hv_mask_some, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end AbcFoundations.Diagonal.RemovalExchange
