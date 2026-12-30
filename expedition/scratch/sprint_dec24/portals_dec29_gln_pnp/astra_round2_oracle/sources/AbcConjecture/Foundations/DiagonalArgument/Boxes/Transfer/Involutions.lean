module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.Node

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure Cy (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  lab : ∀ b : J → Fin 3 → ℕ, (∀ y, CycleLabelTest (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma nonempty_cycleInvolutionData (π : Equiv.Perm J) : Nonempty (Cy π) := by
  obtain ⟨a, σ, a1, a2, a3, a4, a5⟩ := cyc π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (a4 s y).1, fun s y => (a4 s y).2.1, fun s y => (a4 s y).2.2.1,
    fun s y => (a4 s y).2.2.2, a5⟩

namespace Cy
variable {π : Equiv.Perm J} (C : Cy π) {k : ℕ}

def ro (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := vn k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma fix_iff (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma involution_ne_of_ro {s y} (h : C.ro s y) : C.σ s y ≠ y := fun e => by simp [ro, e] at h
lemma ro_involution_iff_not_ro {s y} (h : C.σ s y ≠ y) : C.ro s (C.σ s y) ↔ ¬ C.ro s y := by
  simp only [ro, C.inv, Ne, C.fix_iff] at h ⊢; omega
lemma ind_ro_add_ind_ro_involution (s y) : (ind (C.ro s y) + ind (C.ro s (C.σ s y)) : F) = ind (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.ro s y := fun t => C.involution_ne_of_ro t h
    simp [h, this]
  · by_cases t : C.ro s y <;> simp [C.ro_involution_iff_not_ro h, h, t]
lemma lb_u (hk : card J ≤ 2 ^ k) (y b i) : lb (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  nv_vn_of_lt_two_pow ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma cb_u_eq_ind_ro (hk : card J ≤ 2 ^ k) (e s y b) :
    cb e (C.u k y) (some (s, b)) = ind (C.ro s (cond b y (C.σ s y))) := by
  cases b <;> simp [cb, C.lb_u hk, ro, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma ptag_eq_iff_same_pair (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    pairTag e₁ (C.u k y) s (ind (C.ro s y)) = pairTag e₁ (C.u k z) s (ind (C.ro s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, vn k (C.a i j) t = vn k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← binaryValue_injective.eq_iff, nv_vn_of_lt_two_pow ((C.lt ..).trans_le hk), nv_vn_of_lt_two_pow ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.fix_iff s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.ro s y <;> by_cases b : C.ro s z <;>
    simp only [funext_iff, pairTag, ind_eq_one, a, b, ite_true, ite_false, ext_eq, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold ro at a b <;> grind

end Cy

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure EncodesPermutation (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma EncodesPermutation.act {c : J → Option (Bool × Fin τ) → F} (h : EncodesPermutation c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def slots (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × SwapAuxiliaryIndex R w → F) (p : (J × NodeSlot R) × SlotBitIndex R τ w) : F :=
  slot e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (cb (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma labels_forced (h : EncodesPermutation c π) (C : Cy π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × SwapAuxiliaryIndex R w → F}
    (h1 : ∀ j, CycleLabelTest (Fintype.equivFin J j) (lb (u j) true) (lb (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : PairCheckIndicator (slots e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [pairCheckIndicator_eq] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, b1, b2, b3, b4, -⟩ := ind_ne h3 (z, .inl false) t
      rw [funext_iff] at b2 b4
      rcases s with (_ | _) | s
      · exact absurd rfl b3
      · rw [← (h.tag z j t b1).1 fun i => b2 (.inr i)]
        exact ((ext_eq e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 b4 p).symm
      · simpa [slots, slot] using b2 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.lab fun z => lb (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [lb, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (eq_vn_of_nv_eq (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (eq_vn_of_nv_eq (this _ i)) j)

lemma pairCheck_labels (h : EncodesPermutation c π) (C : Cy π) :
    PrP (fun p : J × Bool => c p.1 none = 1) (fun p => ind p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (ind (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (pairCheck_iff_of_involution (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [Cy.u])
  rintro ⟨y, b⟩ t
  have t' := (h.act (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.act y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.act y).2 t)
  have := h.tag z _ t₁ ((h.act y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma pairCheck_round_iff (hk : card J ≤ 2 ^ k) (C : Cy π) (m : J → Bool × SwapAuxiliaryIndex R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (vl : J → V) :
    PrP (fun y => ind (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => ind (C.ro s y))
      (fun y => Sum.elim (fun i => (ind (some (s, o) = i) : F)) (pairTag e₁ (C.u k y) s (ind (C.ro s y)))) vl ↔
    ∀ y, ind (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → vl y = vl (C.σ s y) := by
  refine pairCheck_iff_of_involution (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := ind_ne (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.ptag_eq_iff_same_pair e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.ro s y <;> simp [C.ro_involution_iff_not_ro n', a]

lemma pairCheckIndicator_slots (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : Cy π) (m : J → Bool × SwapAuxiliaryIndex R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    PairCheckIndicator (slots e₁ e₂ e₃ c (C.u k) m) = ind (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [pairCheckIndicator_eq]
  refine ind_congr ?_
  rw [pairCheck_iff_forall_cover (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (ind_eq_one.1 (this.symm.trans (ind_eq_one.2 rfl))).symm), Option.forall]
  refine (and_iff_right (pairCheck_labels e₂ h C)).trans ?_
  simp only [Function.comp_def, slots, slot, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.cb_u_eq_ind_ro hk, C.ind_ro_add_ind_ro_involution, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (pairCheck_round_iff e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (ext_eq e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((pairCheck_round_iff e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((pairCheck_round_iff e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma slots_act (hk : card J ≤ 2 ^ k) (C : Cy π) (m : J → Bool × SwapAuxiliaryIndex R w → F) (y s o) :
    slots e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      ind (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [slots, slot, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.cb_u_eq_ind_ro hk, C.ind_ro_add_ind_ro_involution]
lemma slots_role (hk : card J ≤ 2 ^ k) (C : Cy π) (m : J → Bool × SwapAuxiliaryIndex R w → F) (y s o) :
    slots e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = ind (C.ro s y) := by
  simp only [slots, slot, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.cb_u_eq_ind_ro hk]
lemma slots_label_apply (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × SwapAuxiliaryIndex R w → F) (y b) :
    slots e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end AbcFoundations.Diagonal.Transfer
