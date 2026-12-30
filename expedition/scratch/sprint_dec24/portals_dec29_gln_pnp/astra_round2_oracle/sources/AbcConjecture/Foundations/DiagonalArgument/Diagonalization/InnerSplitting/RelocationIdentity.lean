module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.CellRewriting
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CoverRelocation
variable [Val] {J J' Kt P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def slotNo (j : J') : ℕ := Fintype.equivFin J' j

lemma slotNo_lt (j : J') : slotNo j < card J' := (Fintype.equivFin J' j).2
lemma slotNo_inj {i j : J'} (h : slotNo i = slotNo j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma slotNo_surj {n : ℕ} (h : n < card J') : ∃ j : J', slotNo j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [slotNo]⟩

def normalItemControl (cd : ℕ → Kt → F) (S : J → Prop) (j : J) : Bool ⊕ Kt → F :=
  Sum.elim (fun b => cond b (ind (S j)) 0) (cd (rk S j))
def largeSlotControl (cd : ℕ → Kt → F) (S : J → Prop) (j : J') : Bool ⊕ Kt → F :=
  Sum.elim (fun b => cond b (ind (slotNo j < cn S)) 1) (cd (slotNo j))
def ControlsMatchActiveBits (cd : ℕ → Kt → F) (c : J → Bool ⊕ Kt → F) (c' : J' → Bool ⊕ Kt → F) : Prop :=
  c = normalItemControl cd (fun j => c j (.inl true) = 1) ∧ c' = largeSlotControl cd fun j => c j (.inl true) = 1
def PrC (c : J → Bool ⊕ Kt → F) (c' : J' → Bool ⊕ Kt → F) (v : J → Y) (v' : J' → Y) : Prop :=
  PrP (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → Kt → F} {S : J → Prop}

lemma control_iff_eq_normalItem_largeSlot (c : J → Bool ⊕ Kt → F) (c' : J' → Bool ⊕ Kt → F) :
    ControlsMatchActiveBits cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = normalItemControl cd S ∧ c' = largeSlotControl cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [ControlsMatchActiveBits, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, normalItemControl cd S j (.inl true) = 1 ↔ S j := fun j => ind_eq_one
    exact ⟨by rw [ControlsMatchActiveBits, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma pairCheck_slotControl_iff (hS : cn S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : PrC (normalItemControl cd S) (largeSlotControl cd S) v v' ↔ ∀ j j', S j → rk S j = slotNo j' → v j = v' j' := by
  have lt : ∀ j, S j → rk S j < card J' := fun j h => (rk_lt h).trans_le hS
  simp only [PrC, PrP, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, normalItemControl, largeSlotControl, cond, ind_eq_one]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ rk_lt a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := slotNo_surj (lt j a)
      refine .inr ⟨j', e ▸ rk_lt a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (rk_inj b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (slotNo_inj ((hcd _ (lt j a) _ (slotNo_lt i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := rk_surj a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (rk_inj b' b ((hcd _ (slotNo_lt j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (slotNo_inj (hcd _ (slotNo_lt j') _ (slotNo_lt i) t).symm))

lemma slots_sum [Fintype Y] [Zero Y] (hS : cn S ≤ card J') (p : J → Y) (V : Y → WeightRing) :
    ∑ y : J' → Y, ind (∀ j j', S j → rk S j = slotNo j' → p j = y j') *
      ∏ j', (if slotNo j' < cn S then V (y j') else ind (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, ind (∀ j, S j → rk S j = slotNo j' → p j = v) *
      (if slotNo j' < cn S then V v else ind (v = 0)) =
      (nth S (slotNo j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : nth S (slotNo j') with _ | j
    · have h := nth_none.1 e
      have : ∀ v, ∀ j, S j → rk S j = slotNo j' → p j = v := fun v j a b => absurd (rk_lt a) (b ▸ h.not_gt)
      simpa [ind_pos (this _), h.not_gt] using sum_ind' (K := WeightRing) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := nth_eq.1 e
      have : ∀ v, (∀ i, S i → rk S i = slotNo j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [rk_inj a' a (b'.trans b.symm)]⟩
      have l : slotNo j' < cn S := b ▸ rk_lt a
      simp [this, l, a]
  rw [← prod_opt (fun j' : J' => nth S (slotNo j')) _ fun j h => ?_]
  · simp only [← one, ← sum_pi_prod]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_ind, ind_congr forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := slotNo_surj ((rk_lt a).trans_le hS)
    exact ⟨j', nth_eq.2 ⟨a, e.symm⟩, fun i q => slotNo_inj ((nth_eq.1 q).2.symm.trans e.symm)⟩

def normalItemFactor (Rn : (P ⊕ W₀ → F) → WeightRing) (a : F) (p : P → F) (w : W₀ → F) : WeightRing :=
  if a = 1 then ind (w = 0) else Rn (Sum.elim p w)
def bigF (Rn : (P ⊕ W₀ → F) → WeightRing) (a : F) (p : P → F) (w : W₀ → F) : WeightRing :=
  if a = 1 then Rn (Sum.elim p w) else ind (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype Kt]

lemma sum_normalItemFactor_mul (Rn : (P ⊕ W₀ → F) → WeightRing) {E : (W₀ → F) → WeightRing} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, normalItemFactor Rn (ind s) p w * E w = if s then 1 else ∑ w, Rn (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [normalItemFactor, a, h]
lemma sum_bigF_mul (Rn : (P ⊕ W₀ → F) → WeightRing) {E : (W₀ → F) → WeightRing} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, bigF Rn (ind s) p w * E w = if s then ∑ w, Rn (Sum.elim p w) * E w else ind (p = 0) := by
  by_cases a : s
  · simp [bigF, a]
  · by_cases b : p = 0 <;> simp [bigF, a, b, h]

def net (cd : ℕ → Kt → F) (R₀ : (P ⊕ W₀ → F) → WeightRing) (R₁ : (P ⊕ W₁ → F) → WeightRing) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ Kt → F) (c' : J' → Bool ⊕ Kt → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : WeightRing :=
  ind (ControlsMatchActiveBits cd c c') * ((∏ j, ind (c j (.inl true) = 1 ↔ S j) * normalItemFactor R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', bigF R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem net_sum (hS : cn S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → WeightRing) (R₁ : (P ⊕ W₁ → F) → WeightRing) {E₀ : (W₀ → F) → WeightRing} {E₁ : (W₁ → F) → WeightRing} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {pay : (P → F) → Y} (hp : pay.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ Kt → F, ∑ y, ∑ w, ∑ w', net cd R₀ R₁ S p c c' y w w' *
      (ind (PrC c c' (fun j => pay (p j)) fun j => pay (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ Kt → F) y w w', net cd R₀ R₁ S p c c' y w w' *
      (ind (PrC c c' (fun j => pay (p j)) fun j => pay (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ind (c = normalItemControl cd S) * (ind (c' = largeSlotControl cd S) * (ind (PrC c c' (fun j => pay (p j)) fun j => pay (y j)) *
        ((∏ j, normalItemFactor R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, bigF R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (ind (c = _)), ind_mul, ← ind_congr (control_iff_eq_normalItem_largeSlot c c'), ← ind_mul]
    simp only [net, prod_mul_distrib, prod_ind]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_ind']
  rw [sum_pi_prod fun j w => normalItemFactor R₀ (normalItemControl cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_pi_prod fun j w => bigF R₁ (largeSlotControl cd S j (.inl true)) (y j) w * E₁ w]
  simp only [pairCheck_slotControl_iff hS hcd, hp.eq_iff, normalItemControl, largeSlotControl, Sum.elim_inl, cond, sum_normalItemFactor_mul _ h₀, sum_bigF_mul _ h₁,
    mul_left_comm (ind _), ← mul_sum]
  rw [slots_sum hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end CoverRelocation
end
end AbcFoundations.Diagonal
