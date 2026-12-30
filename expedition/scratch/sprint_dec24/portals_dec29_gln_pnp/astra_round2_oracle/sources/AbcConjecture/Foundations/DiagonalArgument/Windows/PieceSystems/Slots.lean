module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems.EvaluatorCorrectness
public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems.Packing

@[expose] public section

namespace AbcFoundations.Diagonal.Wins
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a kb : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin (a + 1)) (cd : 𝓜.Kd → Fin kb → F)
variable {X Λ C T Wi : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype Wi] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BitWord l) → WeightRing)

abbrev WindowClassPlace (Wi : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := Wi × Fin (2 ^ (M - j))
def activeItems (v : X) : Bool → C ⊕ Λ → Prop := act (st v) (op v)
def windowPiece (j : Wi) (p : WindowPlace J M) : Option X := occ γ (activeItems st op) (WindowClassPlace Wi J M) ⟨p.1, j, p.2⟩
def globalWordAtSlot (j : Wi) (s : Slo J M) : Option T :=
  (windowPiece γ st op j s.1).bind fun v => (nth (activeItems st op v true) s.2).bind (itg (st v))
def windowLists (cl : Option Λ ↪ (Fin J → F)) (j : Wi) (y : WindowListIndex J M γ kb l (a + 1)) : F :=
  (windowPiece γ st op j y.1).elim 0 fun v => (nth (activeItems st op v y.2.1) y.2.2.1).elim 0 (isb e cd (st v) (op v) cl) y.2.2.2
def Packed (Wi : Type) [Fintype Wi] (J M : ℕ) : Prop := ∀ v, ∃! p : Wi × WindowPlace J M, windowPiece γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_places_mul_two_pow (h : J ≤ M) (j : Fin (J + 1)) : card (WindowClassPlace Wi J M j) * 2 ^ j.1 = card Wi * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma packed (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + cn (activeItems st op v true)) + cn (activeItems st op v false)) ≤ card Wi * (2 ^ M * γ)) :
    Packed γ st op Wi J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := existsUnique_place_of_piece (Pl := WindowClassPlace Wi J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_places_mul_two_pow hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma cn_le_of_windowPiece_eq_some {j : Wi} {p : WindowPlace J M} {v : X} (h : windowPiece γ st op j p = some v) (b : Bool) :
    cn (activeItems st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := cn_le_of_occupant_eq_some h b

lemma eq_some {j : Wi} {s : Slo J M} {t : T} : globalWordAtSlot γ st op j s = some t ↔ ∃ v i, windowPiece γ st op j s.1 = some v ∧
    nth (activeItems st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [globalWordAtSlot, Option.bind_eq_some_iff, itg, Option.join_eq_some_iff]

lemma slot_unique (h : Packed γ st op Wi J M) {s s' : Wi × Slo J M} {v : X} {i : C ⊕ Λ}
    (c : windowPiece γ st op s.1 s.2.1 = some v) (d : nth (activeItems st op v true) s.2.2 = some i)
    (c' : windowPiece γ st op s'.1 s'.2.1 = some v) (d' : nth (activeItems st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (nth_inj d d')]

lemma exists_wtg_eq_some_iff (h : Packed γ st op Wi J M) (t : T) :
    (∃ (j : Wi) (s : Slo J M), globalWordAtSlot γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := eq_some.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (nth_ex (cn_le_of_windowPiece_eq_some hp true) (.inr i)).1 (by simp [activeItems, act, itg, hi])
  exact ⟨j, ⟨p, s⟩, eq_some.2 ⟨v, i, hp, hs, hi⟩⟩

lemma forall_wtg_ne_iff (h : Packed γ st op Wi J M) (t : T) :
    (∀ (j : Wi) (s : Slo J M), globalWordAtSlot γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, exists_wtg_eq_some_iff h]

lemma existsUnique_windowTag (h : Packed γ st op Wi J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : Wi × Slo J M, globalWordAtSlot γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (exists_wtg_eq_some_iff h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, c3⟩ := eq_some.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := eq_some.1 hs'
  cases (hu (v, i) c3).trans (hu (v', i') d3).symm
  exact slot_unique h d1 d2 c1 c2

lemma card_windowTag_le (h : Packed γ st op Wi J M) {A : Type} (S : A → T) :
    #{s : Wi × Slo J M | ∃ t, globalWordAtSlot γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : Wi × Slo J M) => windowPiece γ st op s.1 s.2.1 = some p.1 ∧
    nth (activeItems st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, c3⟩ := eq_some.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, c3⟩, c1, c2⟩
  · exact slot_unique h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma val_ofNat (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (p2 (by omega)) (by cases b <;> simp [hγ]))))

def pieceValue (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BitWord l) → WeightRing) (x : T → BitWord l) (v : X) : WeightRing :=
  ∑ w : Λ → BitWord l, ind (∀ i, Sat x (st v i) (w i)) * ∏ c, op v c w

lemma Ew_windowLists_eq_prod_pieceValue {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (hop : ∀ v c, op v c = 1 ∨ 𝓜.At Λ (op v c)) (x : T → BitWord l) (j : Wi) :
    WindowEvaluator e cd J M γ (Sum.elim (windowLists e cd γ st op cl j) fun p => (globalWordAtSlot γ st op j p.1).elim 0 x p.2) =
      ∏ p : WindowPlace J M, (windowPiece γ st op j p).elim 1 (pieceValue st op x) := by
  simp only [WindowEvaluator, Sum.elim_inl, Sum.elim_inr, windowLists, globalWordAtSlot, val_ofNat hγ _ true, val_ofNat hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : windowPiece γ st op j p with _ | v
  · refine (Ev_eq e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [act]) (by rintro (_ | _) <;> simp [act, itg]) (by simp)
      x).trans ?_
    simpa [Sat, funext_iff] using sum_ind' (K := WeightRing) (0 : Λ → BitWord l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact Ev_eq e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => nth (activeItems st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => nth (activeItems st op v true) s) hl hc h0 (hop v) (nth_ex (cn_le_of_windowPiece_eq_some hp false))
      (nth_ex (cn_le_of_windowPiece_eq_some hp true)) (fun _ _ _ p q => Fin.ext (nth_inj p q)) x

lemma prod_windowEvaluator (h : Packed γ st op Wi J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (hop : ∀ v c, op v c = 1 ∨ 𝓜.At Λ (op v c)) (x : T → BitWord l) :
    ∏ j : Wi, WindowEvaluator e cd J M γ (Sum.elim (windowLists e cd γ st op cl j) fun p => (globalWordAtSlot γ st op j p.1).elim 0 x p.2) =
      ∏ v, pieceValue st op x v := by
  simp only [Ew_windowLists_eq_prod_pieceValue e cd hl hc h0 hγ hop]
  rw [← Fintype.prod_prod_type']
  exact prod_opt (fun q : Wi × WindowPlace J M => windowPiece γ st op q.1 q.2) _ fun v _ => h v

lemma sum_cn_activeItems_false : ∑ v, cn (activeItems st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [cn, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_cn_activeItems_true : ∑ v, cn (activeItems st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [cn, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [activeItems, act, itg, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_pinned_le {Lg Tg : Type} [Fintype Lg] {st : X → Λ → Option (Option (Lg ⊕ Tg))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card Lg + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma weight_le_any {Z : ℕ} (hγ : 1 ≤ γ) (hZ : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + cn (activeItems st op v true)) + cn (activeItems st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : cn (activeItems st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : cn (activeItems st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ hZ]

end
end AbcFoundations.Diagonal.Wins
