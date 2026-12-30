module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove.Packing

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RoutingMove

def st3 : Bool ⊕ Unit → UseState := Sum.elim some fun _ => none
def IsOneHot (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def code (act : Prop) (g : UseState → WeightRing) (b : Bool ⊕ Unit → F) : WeightRing :=
  ind ((act → IsOneHot b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (st3 t) else 1

lemma code_zero (act : Prop) (g : UseState → WeightRing) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : code act g b = 0 := by
  rw [code, ind_neg, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma code_sum (act : Prop) (g : UseState → WeightRing) (s : UseState) : (if act then g s else ind (s = none)) =
    ∑ b : Bool ⊕ Unit → F, ind (∀ c, b (.inl c) = ind (s = some c)) * code act g b := by
  have two : ∀ Φ : (Unit → F) → WeightRing, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_sum_pi]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_ind']
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [code, IsOneHot, ha, st3, Fintype.prod_sum_type, ind_eq]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : WordAlphabet}

abbrev RouterUseIndexBit (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def wid (β ld r : ℕ) (b : RouterUseIndexBit z H → F) (i : RouterUseIndexBit z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then routerLoad (card H) β ld (st3 i.2) else 0
def heavy (r : ℕ) (b : RouterUseIndexBit z H → F) : ℕ := nb fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma count_active_le (T : Type) [Fintype T] : nb (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : nb (fun i : Fin z => i < r) ≤ r := by simp [predicateCount_eq_card_filter, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [predicateCount_eq_sum_ite, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma heavyActiveUseCount_le (b : RouterUseIndexBit z H → F) : heavy r b ≤ r * card H * 2 :=
  (predicateCount_mono fun _ h => h.1).trans ((count_active_le Bool).trans_eq (by simp))

lemma load_le (b : RouterUseIndexBit z H → F) :
    ∑ i, wid β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * heavy r b := by
  have e : ∑ i, wid β ld r b i = ∑ p : (Fin z × H) × Bool, wid β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, wid β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((count_active_le (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [predicateCount_eq_sum_ite, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [wid]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [heavy, predicateCount_eq_sum_ite, mul_sum]
    exact sum_congr rfl fun p _ => by simp [wid, st3, routerLoad]

lemma load_le' (b : RouterUseIndexBit z H → F) : ∑ i, wid β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (load_le b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (heavyActiveUseCount_le b)) _).trans_eq (by ring))

def edge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma edge_inc (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, edgeEndpoint fl (edge fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [edgeEndpoint, edge]⟩]

def useWeight (fl : G → Equiv.Perm H) (A : RouterTable 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : UseState) : WeightRing :=
  ∑ θ : H × G → Fin (routerLoad (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (edge fl v q.1) q.2)

def bad (r : ℕ) (b : RouterUseIndexBit z H → F) : Option (Fin z × H) → Prop
  | none => #{i : RouterUseIndexBit z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsOneHot fun t => b (j, t)

lemma count_bad_le (b : RouterUseIndexBit z H → F) : nb (bad r b) ≤ 1 + r * card H := by
  rw [predicateCount_eq_sum_ite, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← predicateCount_eq_sum_ite fun j => bad r b (some j)]
  refine (predicateCount_le_of_surjOn (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using count_active_le (z := z) (H := H) (r := r) Unit

lemma not_bad (b : RouterUseIndexBit z H → F) : (∀ i, ¬ bad r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsOneHot fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, bad, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def routerUsesOpAtNode (fl : G → Equiv.Perm H) (A : H → RouterTable 𝓦.W H G β ld) (cu : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : RouterUseIndexBit z H → F) (v : H) (c : RouterUseIndexBit z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → WeightRing :=
  c.elim (fun i => packOp (edge fl) (fun v w => A i.1.2 (st3 i.2) v fun l => w (l.map (cu v i.1) id))
    (i.1.1 < r ∧ b i = 1) (off (wid β ld r b) i) v) fun i _ => ind (¬ bad r b i)

lemma go_routerUsesOpAtNode [Nonempty H] (fl : G → Equiv.Perm H) (A : H → RouterTable 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.At _ (A q s v))
    (cu : H → Fin z × H → Bool × Fin β → Λ) (b : RouterUseIndexBit z H → F) (hz : ∑ i, wid β ld r b i ≤ z) :
    IsStaticGadget (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (edgeEndpoint fl)
      (fun _ => ∑ i, wid β ld r b i)
      (fun x => ∏ j : Fin z × H, code (j.1 < r) (useWeight fl (A j.2) fun v t => x v (cu v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, edgeEndpoint fl s.1 c = v) ∧ s.2 < ∑ i, wid β ld r b i)
      (routerUsesOpAtNode fl A cu r b) := by
  obtain ⟨h1, h2, h3⟩ := PackedStaticGadget.guard (go_pack (Λ := Λ) (edge fl) (edge_inc fl) (fun i : RouterUseIndexBit z H => i.1.1 < r ∧ b i = 1)
    (fun i => routerLoad (card H) β ld (st3 i.2)) (fun i v w => A i.1.2 (st3 i.2) v fun l => w (l.map (cu v i.1) id))
    (fun i v => WordAlphabet.comp (hA ..) _) (wd := wid β ld r b) (fun i => by rw [wid]; congr) rfl hz) (bad r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have k1 : nb (fun i : RouterUseIndexBit z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (predicateCount_mono fun _ h => h.1).trans ((count_active_le _).trans_eq (by simp))
    have k2 := Nat.mul_le_mul_left (card H * card G) (load_le' (β := β) (ld := ld) (r := r) b)
    have k3 := count_bad_le (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (cu v j) id l)) = Sum.elim (fun t => x v (cu v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [code, prod_mul_distrib, prod_ind, not_bad, e, useWeight, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end RoutingMove

end
end AbcFoundations.Diagonal.Splitting
