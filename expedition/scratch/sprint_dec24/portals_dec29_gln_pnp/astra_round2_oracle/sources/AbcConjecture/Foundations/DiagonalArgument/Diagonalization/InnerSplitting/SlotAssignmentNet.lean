module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma Ref.equiv {p : SplittingParameters} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → WeightRing}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → WeightRing} (H : Ref p k f lab V) (e : X' ≃ X) :
    Ref p k (fun x => f (e x)) lab fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => nrm p.Fr.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace Deliver
variable {Lg Tg S Tc Tw : Type} {l : ℕ}

abbrev SlotAssignmentItem (S Lg : Type) (l : ℕ) := Bool × S × Bits l ⊕ Lg × Bits l

def name (nm : S → Option (Lg ⊕ Tg)) : SlotAssignmentItem S Lg l → Option (Lg ⊕ Tg) × Bits l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def bit (v : S → BitWord l) (x : Lg → BitWord l) : SlotAssignmentItem S Lg l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Cons (nm : S → Option (Lg ⊕ Tg)) (v : S → BitWord l) (x : Lg → BitWord l) : Prop :=
  ∀ a b : SlotAssignmentItem S Lg l, name nm a = name nm b → bit v x a = bit v x b

lemma cons_fill (nm : S → Option (Lg ⊕ Tg)) (x : Lg → BitWord l) (y : Tg → BitWord l) :
    Cons nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : SlotAssignmentItem S Lg l, bit (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma Cons.fill {nm : S → Option (Lg ⊕ Tg)} {v : S → BitWord l} {x : Lg → BitWord l} (h : Cons nm v x) :
    ∃ y : Tg → BitWord l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def code (cL : Option Lg → Tc → F) (cw : Option Tg → Tw → F) (n : Option (Lg ⊕ Tg) × Bits l) :
    (Tc ⊕ Tw) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (cL (n.1.bind Sum.getLeft?)) (cw (n.1.bind Sum.getRight?))) n.2

lemma code_inj (cL : Option Lg ↪ (Tc → F)) (cw : Option Tg ↪ (Tw → F)) :
    (code (l := l) cL cw).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := cL.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := cw.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {Wi Ls Sl : Type}

def slotName (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (s : Wi × Sl) : Option (Lg ⊕ Tg) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma slotName_ne {tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)} {t : Tg} :
    (∀ s, slotName tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [slotName, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [slotName, hs] at e
  exact h b j s (e ▸ hs)

lemma slotName_elim (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (x : Lg → BitWord l) (y : Tg → BitWord l) (j : Wi) (s : Sl) :
    (slotName tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold slotName
  rcases tg j s with _ | _ | _ <;> rfl

def slots (w : Wi × (Ls ⊕ Sl × Bits l) → F) (s : Wi × Sl) : BitWord l := fun p => w (s.1, .inr (s.2, p))

def Done (ls : Wi → Ls → F) (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (x : Lg → BitWord l)
    (w : Wi × (Ls ⊕ Sl × Bits l) → F) : Prop :=
  (∀ k : Wi × Ls, w (k.1, .inl k.2) = ls k.1 k.2) ∧ Cons (slotName tg) (slots w) x

lemma sum_done [Fintype Tg] [Fintype Wi] [Fintype Ls] [Fintype Sl] {E : (Ls ⊕ Sl × Bits l → F) → WeightRing}
    {ls : Wi → Ls → F} {tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)} {v : (Lg → BitWord l) → WeightRing} (h : IsValidWindowSystem E ls tg v)
    (x : Lg → BitWord l) : v x = ∑ w, ind (Done ls tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← slotName_ne, ← slotName_elim]
  refine sum_ind_bij' (fun y k => Sum.elim (ls k.1) (fun p => (slotName tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, cons_fill _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, slotName tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, hv⟩ := hw.2.fill
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (hv (j, s)) p).symm]

abbrev WindowControlBit (Wi Ls Sl Tc Tw : Type) := Wi × (Ls ⊕ Sl × (Tc ⊕ Tw ⊕ Unit))

def tag (cL : Option Lg → Tc → F) (c : WindowControlBit Wi Ls Sl Tc Tw → F) : SlotAssignmentItem (Wi × Sl) Lg l → (Tc ⊕ Tw) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (cL (some a.1)) 0) a.2

lemma tag_windowControl {cL : Option Lg → Tc → F} {cw : Option Tg → Tw → F} (h0 : cL none = 0) (h0' : cw none = 0)
    (ls : Wi → Ls → F) (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (a : SlotAssignmentItem (Wi × Sl) Lg l) :
    tag cL (windowControl cL cw ls tg) a = code cL cw (name (slotName tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [tag, code, name, slotName, windowControl, h0, h0']
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def Chk (cL : Option Lg → Tc → F) (c : WindowControlBit Wi Ls Sl Tc Tw → F) (x : Lg → BitWord l)
    (w : Wi × (Ls ⊕ Sl × Bits l) → F) : Prop :=
  (∀ k : Wi × Ls, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : SlotAssignmentItem (Wi × Sl) Lg l, tag cL c a = tag cL c b → bit (slots w) x a = bit (slots w) x b

lemma check_windowControl_iff {cL : Option Lg ↪ (Tc → F)} {cw : Option Tg ↪ (Tw → F)} (h0 : cL none = 0) (h0' : cw none = 0)
    (ls : Wi → Ls → F) (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (x : Lg → BitWord l)
    (w : Wi × (Ls ⊕ Sl × Bits l) → F) : Chk cL (windowControl cL cw ls tg) x w ↔ Done ls tg x w := by
  simp only [Chk, tag_windowControl h0 h0', (code_inj cL cw).eq_iff]
  rfl

lemma plainNet_slot_assignment_check [Fintype Lg] [Fintype Wi] [Fintype Ls] [Fintype Sl] [Fintype Tc] [Fintype Tw] {ι : Type} {σ : ℕ}
    (cL : Option Lg → Tc → F) (rc : WindowControlBit Wi Ls Sl Tc Tw → ι) (rx : Lg × Bits l → ι)
    (rw : Wi × (Ls ⊕ Sl × Bits l) → ι) (hσ : card (SlotAssignmentItem (Wi × Sl) Lg l) ≤ 2 ^ σ) :
    IsTableFreeNet (card (Wi × Ls) + 1000 * card (SlotAssignmentItem (Wi × Sl) Lg l) * (card Tc + card Tw + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => ind (Chk cL (fun k => z (rc k)) (fun o p => z (rx (o, p))) fun k => z (rw k)) := by
  let := Val.nil
  have cons := consistencyPlainNet_holds ι (SlotAssignmentItem (Wi × Sl) Lg l) ((Tc ⊕ Tw) ⊕ Fin l) Unit σ (fun z => tag cL fun k => z (rc k))
    (fun z a _ => bit (slots fun k => z (rw k)) (fun o p => z (rx (o, p))) a) hσ ?_ ?_
  · refine plainNet_congr (isPlainNet_mono (plainNet_and (isPlainNet_forall fun k : Wi × Ls => isPlainNet_one_ind (Lit.var (rw (k.1, .inl k.2)))
      (Lit.var (rc (k.1, .inl k.2))) (Lit.var (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => ind_congr ?_
    simp only [Chk, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [Lit.const _, Lit.const _, Lit.var _, Lit.const _]
    · have : Nonempty ι := ⟨rx (o, p)⟩
      exact Lit.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [Lit.const _, Lit.var _]
    · exact Lit.var _

lemma card_slotItem_le [Fintype Lg] [Fintype Wi] [Fintype Ls] [Fintype Sl] :
    card (SlotAssignmentItem (Wi × Sl) Lg l) ≤ 2 * (card Wi * card (Ls ⊕ Sl × Bits l) + card (Lg × Bits l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma card_control_bits_le [Fintype Wi] [Fintype Ls] [Fintype Sl] (Λ : ℕ) :
    card (WindowControlBit Wi Ls Sl (Fin Λ) (Fin Λ)) ≤ card Wi * card (Ls ⊕ Sl × Bits l) * (2 * Λ + 1) := by
  have hS : card Sl ≤ card Sl * card (Bits l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma size_le [Fintype Lg] [Fintype Wi] [Fintype Ls] [Fintype Sl] (Λ : ℕ) :
    card (WindowControlBit Wi Ls Sl (Fin Λ) (Fin Λ)) + (card (Wi × Ls) +
      1000 * card (SlotAssignmentItem (Wi × Sl) Lg l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card Wi * card (Ls ⊕ Sl × Bits l) + card (Lg × Bits l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card Wi * card (Ls ⊕ Sl × Bits l) + card (Lg × Bits l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have hm3 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (WindowControlBit Wi Ls Sl (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (card_control_bits_le (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (Wi × Ls) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (SlotAssignmentItem (Wi × Sl) Lg l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := card_slotItem_le (Lg := Lg) (Wi := Wi) (Ls := Ls) (Sl := Sl) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma net [Fintype Lg] [Fintype Tg] [Fintype Wi] [Fintype Ls] [Fintype Sl] {R X : Type} {Λ s : ℕ}
    (e : X ≃ Lg × Bits l) {cL : Option Lg ↪ (Fin Λ → F)} {cw : Option Tg ↪ (Fin Λ → F)} (h0 : cL none = 0)
    (h0' : cw none = 0) {ls : (R → F) → Wi → Ls → F} {tg : (R → F) → Wi → Sl → Option (Lg ⊕ Tg × Bool)}
    (hF : Fn s fun κ => windowControl cL cw (ls κ) (tg κ)) (hΛ : card (SlotAssignmentItem (Wi × Sl) Lg l) ≤ 2 ^ Λ) :
    IsTableFreeNet (s + 10 ^ 6 * (card Wi * card (Ls ⊕ Sl × Bits l) + card (Lg × Bits l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ Wi × (Ls ⊕ Sl × Bits l) → F => ind (Done (ls fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.nil
  have key := Fn.use (hF.computedFunction_rename (R := (R ⊕ X) ⊕ Wi × (Ls ⊕ Sl × Bits l)) fun r => .inl (.inl r))
    (plainNet_slot_assignment_check cL .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine plainNet_congr (isPlainNet_mono key ?_) fun z => ind_congr (check_windowControl_iff h0 h0' ..).symm
  have := size_le (Lg := Lg) (Wi := Wi) (Ls := Ls) (Sl := Sl) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end Deliver
end
end AbcFoundations.Diagonal
