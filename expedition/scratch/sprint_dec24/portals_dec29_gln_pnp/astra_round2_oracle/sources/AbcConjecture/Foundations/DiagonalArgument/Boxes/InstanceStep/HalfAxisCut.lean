module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.SecondExpansion

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J Kt T : Type} [Fintype J] [Fintype Kt] [Fintype T]
  (A : RemovalHostPair x w) (Lc : Trs J Kt T x w) (c : J → Bool ⊕ Kt → F)

abbrev InstanceVariable (J Kt : Type) (x w : ℕ) := J × ((Bool ⊕ Kt) ⊕ Ln x w) ⊕ Bool × J × Ln x w
def HalfAxisCutCondition : Prop := ∀ h a m,
  Cut (Sum.elim (fun q : Bool × (Ln x w ⊕ HalfAxisShareIndex x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × Ln x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def gain (x w : ℕ) (α : J × TSl (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def TrCut (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ Kt) → F), IsValidPairControl (fun j k => c (j, k)) →
  ∀ α : J × TSl (x + 1) → F, Cut (fun r : J × Ln κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + gain x w α)
    fun z => ∑ y, ind (∀ j, y (j, .inl (.inl true)) = α j) * (Lc κ (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y)
def Core (m : J → MaskIndex x → F) (α : TransferKind₂ x → J × TSl (x + 1) → F) (z : InstanceVariable J Kt x w → F) : WeightRing :=
  ∑ σ : J × HalfAxisShareIndex x w → F, (∑ θ : J → AuxiliarySlotIndex x × Fin w → F, ind (∀ j, θ j = θ (mate c j)) *
    Phi A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, ind (∀ j, Y (j, .inl (.inl true)) = α κ j) * (tr Lc c m (fun j q => σ (j, q)) κ Y * PairCheckIndicator Y)

lemma cut_facesEqualIndicator {Λ : Type} (sd : Λ → Bool) (r : Bool × Ln x w → Λ) : Cut sd (x * w) fun z => FacesEqualIndicator fun q => z (r q) :=
  ((Cut.prod fun k => (Cut.wire_cut_indicator_eq (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_ind _).symm

def sides (h : Bool) : InstanceVariable J Kt x w ⊕ J × HalfAxisShareIndex x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def share (h : Bool) (m : MaskIndex x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def phiAt (m : J → MaskIndex x → F) (z : InstanceVariable J Kt x w ⊕ J × HalfAxisShareIndex x w → F) (j : J) (θ : AuxiliarySlotIndex x × Fin w → F) : WeightRing :=
  phi A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A Lc c} {π : J → J} {m : J → MaskIndex x → F}
lemma cut_of_inactive_item (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    Cut (sides c h) (share h (m j) w) fun y => ∑ θ, phiAt A c m y j θ := by
  refine (((Cut.prod fun q => Cut.loc (T := fun y => ind (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cut_facesEqualIndicator (sides c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [share, z])).congr fun y => ?_
  have e : ∀ θ : AuxiliarySlotIndex x × Fin w → F, Sum.elim (0 : MaskIndex x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [phiAt, phi, a, z, ite_false, e, ← ind_mul, mul_assoc, sum_ind', prod_ind,
    funext_iff (g := (0 : HalfAxisShareIndex x w → F)), Pi.zero_apply]

lemma cut_pair (h0 : IsBlindIndependentOfFaces A) (h2 : HalfAxisCutCondition A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    Cut (sides c h) (share h (m j) w + share h (m j') w) fun y => ∑ θ, phiAt A c m y j θ * phiAt A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).cut_reindex (sd' := sides c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [sides, k])).mul
    (cut_facesEqualIndicator (sides c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [share, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [phiAt, phi, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma cut_tr (h3 : TrCut Lc γ) (h : Bool) (κ : TransferKind₂ x) (v : IsValidPairControl fun j k => ck c (fun j => m j (.inr κ)) (j, k))
    (α : J × TSl (x + 1) → F) : Cut (sides c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + gain x w α else 0)
      fun y => ∑ Y, ind (∀ j, Y (j, .inl (.inl true)) = α j) * (tr Lc c m (fun j q => y (.inr (j, q))) κ Y * PairCheckIndicator Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).cut_reindex (sd' := sides c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [sides, e, ck]
  · refine Cut.loc false fun y y' o => ?_
    have : ∀ q : J × Ln κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [sides, e])
    simp only [tr, this]

lemma share_add (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, share h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have b2 : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← wt_comm fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have b3 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at b2
  simp only [share, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, b3, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right b2 w.cast_nonneg]

lemma cut_core (h0 : IsBlindIndependentOfFaces A) (h2 : HalfAxisCutCondition A) (h3 : TrCut Lc γ) (v : IsValidPairControl c) (z : ∀ j, IsAdmissibleMask (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (mate c j)) (α : TransferKind₂ x → J × TSl (x + 1) → F) (h : Bool) :
    Cut (Sum.elim (fun _ => false) fun q : Bool × J × Ln x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, gain x w (α (h, κ))) (Core A Lc c m α) := by
  have hi := mate_inv c v
  have one : ∀ j : {j // Rep c j}, Cut (sides c h)
      (share h (m j) w + if mate c j = j then 0 else share h (m (mate c j)) w)
      fun y => ∑ θ, phiAt A c m y j θ * if mate c j = j then 1 else phiAt A c m y (mate c j) θ := fun ⟨j, a⟩ => by
    by_cases n : mate c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using cut_of_inactive_item h (flag_ne_one_of_inv_of_fixed hi n) ((z j).1 (flag_ne_one_of_inv_of_fixed hi n))
    · simpa only [n, ite_false] using cut_pair h0 h2 h (flags_of_inv_of_ne hi n a) (e j)
  refine ((Cut.sum _ ((Cut.prod one).mul (Cut.prod fun κ =>
    cut_tr h3 h κ (ck_mate_iff_of_mask (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := share_add (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (inv_rep hi) fun j => share h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← fac (inv_rep hi) fun j θ => phiAt A c m (Sum.elim y σ) j θ]
    rfl

end
end AbcFoundations.Diagonal.InstanceStep
