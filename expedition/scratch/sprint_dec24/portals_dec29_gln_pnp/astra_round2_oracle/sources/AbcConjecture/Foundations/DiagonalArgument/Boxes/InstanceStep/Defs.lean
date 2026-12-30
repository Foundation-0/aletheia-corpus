module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev AuxiliarySlotIndex (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev TransferKind₂ (x : ℕ) := Bool × Fin (x + 2)
abbrev MaskIndex (x : ℕ) := AuxiliarySlotIndex x ⊕ TransferKind₂ x
abbrev MaskAndAuxiliaryIndex (x w : ℕ) := MaskIndex x ⊕ AuxiliarySlotIndex x × Fin w
abbrev RemovalHostPair (x w : ℕ) := Bool → (MaskAndAuxiliaryIndex x w ⊕ (Ln x w ⊕ HalfAxisShareIndex x w) ⊕ Bool × Ln x w → F) → WeightRing
abbrev TransferAuxiliaryIndex (J T : Type) (x w : ℕ) := (J × TSl (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev Trs (J Kt T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ Kt) ⊕ J × Ln c w) ⊕ TransferAuxiliaryIndex J T x w → F) → WeightRing

variable {x w : ℕ} {J Kt T L : Type} [Fintype J] [Fintype Kt] [Fintype T] [Fintype L]
  (A : RemovalHostPair x w) (Lc : Trs J Kt T x w) (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (c : J → Bool ⊕ Kt → F)

def FacesEqualIndicator (t : Bool × L → F) : WeightRing := ind (∀ k, t (false, k) = t (true, k))
def ck (b : J → F) (p : J × (Bool ⊕ Kt)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def ar (u : J → MaskAndAuxiliaryIndex x w → F) (o : Option (AuxiliarySlotIndex x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend et (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def phi (c : Bool ⊕ Kt → F) (u : MaskAndAuxiliaryIndex x w → F) (σ : HalfAxisShareIndex x w → F) (y : Ln x w → F) (t : Bool × Ln x w → F) : WeightRing :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * FacesEqualIndicator t
  else ind (u = 0 ∧ σ = 0) * FacesEqualIndicator t
def tr (m : J → MaskIndex x → F) (σ : J → HalfAxisShareIndex x w → F) (κ : TransferKind₂ x) (y : TransferAuxiliaryIndex J T x w → F) : WeightRing :=
  Lc κ.2 (Sum.elim (Sum.elim (ck c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def mate : J → J := (inv c).choose
def Rep (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def Supp : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hv a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hv a
def IsBlindIndependentOfFaces : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def IsAdmissibleMask (act : F) (m : MaskIndex x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  hv (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * hv fun r => m (.inl r)

lemma ne_one {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma mate_inv (h : IsValidPairControl c) : Inv c (mate c) := (inv c).choose_spec h

variable {A c} {π : J → J}
lemma inv_rep (h : Inv c π) (j) : π (π j) = j ∧ (π j = j → Rep c j) ∧ (π j ≠ j → (Rep c (π j) ↔ ¬ Rep c j)) := by
  have := h j; have := h (π j); have := @ne_one _ (c j (.inl false)); have := @ne_one _ (c (π j) (.inl false))
  grind [Rep]
lemma flags_of_inv_of_ne (h : Inv c π) {j} (n : π j ≠ j) (a : Rep c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [Rep]
lemma flag_ne_one_of_inv_of_fixed (h : Inv c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma inv_act (h : Inv c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma pairs_of_active_subfamily (h : Inv c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    IsValidPairControl (fun j k => ck c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, Mate (fun j k => ck c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.sub _ (fun i m => ⟨not_not.1 fun o => ne_one.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma inv_test (h : Inv c π) (y : J → L → F) :
    (∀ i j, Mate c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.sub c (fun _ a => ⟨a, inv_act h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma supp (h1 : Supp A) {c : Bool ⊕ Kt → F} {u σ y t} (h : phi A c u σ y t ≠ 0) :
    IsAdmissibleMask (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold phi at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := ind_ne (left_ne_zero_of_mul h)
    simp [IsAdmissibleMask, wt, hv, funext_iff]

lemma prod_pairCheckIndicator_eq_valid_mate {u : J → MaskAndAuxiliaryIndex x w → F} (z : ∀ j, IsAdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, PairCheckIndicator (ar et em c u o) = ind (IsValidPairControl c ∧ ∀ j, u j = u (mate c j)) := by
  simp only [PairCheckIndicator, prod_ind, Option.forall]
  refine ind_congr (and_assoc.trans (and_congr (by simp only [IsValidPairControl, Mate, ar, Sum.elim_inl, Sum.elim_inr, ext_eq]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := mate_inv c v
  generalize mate c = π at h
  have k := fun o a => h.sub (V := Fin w) (fun j k => ar et em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => ext_eq et (fun k => c i (.inr k)) fun k => c j (.inr k)
  have k0 : (∀ i j, Mate (fun j k => ar et em c u none (j, .inl k)) i j →
      ∀ k, ar et em c u none (i, .inr k) = ar et em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, inv_act h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(ext_eq em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (ext_eq em _ _).2 e
  rw [k0]
  have k1 := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => ne_one.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((k1 e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (ne_one.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (ne_one.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(k1 e r).1, ((k1 e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma ck_mate_iff_of_mask (h : Inv c π) {m : J → MaskIndex x → F} (z : ∀ j, IsAdmissibleMask (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : TransferKind₂ x) : IsValidPairControl (fun j k => ck c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, Mate (fun j k => ck c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  pairs_of_active_subfamily h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma prod_test (h : Inv c π) {m : J → MaskIndex x → F} {σ : J → HalfAxisShareIndex x w → F} (z : ∀ j, IsAdmissibleMask (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : TransferKind₂ x, ∀ i j, Mate (fun j k => ck c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : TransferKind₂ x => (ck_mate_iff_of_mask (L := Ln κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (ne_one.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (ne_one.1 a))).symm

end
end AbcFoundations.Diagonal.InstanceStep
