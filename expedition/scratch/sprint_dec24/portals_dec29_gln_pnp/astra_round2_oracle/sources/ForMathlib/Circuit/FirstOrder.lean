import ForMathlib.Circuit.Arithmetic

open Finset
open Fintype (card)

namespace Circuit

variable {α β γ δ J : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode δ] [Fintype J]
  {ℓ : ℕ} {σ : GrowthScale} {s Q Q' : ℕ}

variable (ℓ σ s Q) in
@[fun_prop] structure IsListed (m : γ → Multiset α) : Prop where
  size_le : size α ≤ σ s
  le : Q ≤ σ s
  exists_table : ∃ g : γ → Fin Q → Option α, HasCircuitOfLevel ℓ σ s g ∧ ∀ x, items (g x) = m x

variable {m m' : γ → Multiset α} {r : γ → α → Prop}

namespace IsListed

theorem of_table {g : γ → J → Option α} (easy : HasCircuitOfLevel ℓ σ s g)
    (eq : ∀ x, items (g x) = m x) (places : card J = Q := by simp)
    (small : size α ≤ σ s ∧ Q ≤ σ s := by level) : IsListed ℓ σ s Q m := by
  let e := (Fintype.equivFinOfCardEq places).symm
  exact ⟨small.1, small.2, (g · ∘ e), easy.copy (.map e id),
    by simp [← eq, items_eq_sum_singleton, ← e.sum_comp]⟩

section
variable (short : size α ≤ σ s)
include short

@[fun_prop] theorem items (few : card J ≤ σ s) :
    IsListed ℓ σ s (card J) (items : (J → Option α) → _) := of_table .id fun _ => rfl

@[fun_prop] theorem map_univ {f : γ → J → α}
    (h : ∀ j, HasCircuitOfLevel ℓ σ s (f · j)) (few : card J ≤ σ s) :
    IsListed ℓ σ (s + 3) (card J) fun x => univ.1.map (f x) :=
  of_table (g := fun x j => f x j) (.pi (fun j => by first_order [h j]) (by level))
    fun _ => congrFun (Multiset.filterMap_eq_map _) _

@[fun_prop] theorem singleton : IsListed ℓ σ (s + 3) 1 fun a : α => ({a} : Multiset α) :=
  map_univ (J := Unit) short (fun _ => .id) (σ.one_le s)

@[fun_prop] theorem ofList {l : γ → ShortList α} (h : HasCircuitOfLevel ℓ σ s l) :
    IsListed ℓ σ (s + 2) 4 fun x => .ofList (l x).1 :=
  ⟨by level, by level, (places 4 <| l ·), h.mono le_self_add, fun x => items_places (l x).length_le⟩

end

variable (h : IsListed ℓ σ s Q m)
include h

theorem mono ⦃t⦄ (le : s ≤ t) : IsListed ℓ σ t Q m := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  exact of_table (easy.mono le) eq

@[fun_prop] theorem comp {f : δ → γ} (hf : HasCircuitOfLevel ℓ σ s f) :
    IsListed ℓ σ (s + 1) Q fun x => m (f x) := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  exact of_table (easy.comp hf) fun _ => eq _

@[fun_prop] theorem add (h' : IsListed ℓ σ s Q' m') :
    IsListed ℓ σ (s + 2) (Q + Q') fun x => m x + m' x := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  obtain ⟨-, few', g', easy', eq'⟩ := h'
  have both : HasCircuitOfLevel ℓ σ (s + 2) fun x => Sum.elim (g x) (g' x) :=
    .pi (Sum.forall.2 ⟨fun i => .comp (.apply i) easy, fun i => .comp (.apply i) easy'⟩) (by level)
  exact of_table both (by simp [← eq, ← eq', items_eq_sum_singleton])

@[fun_prop] theorem nsmul {n} (le : n ≤ σ s) : IsListed ℓ σ (s + 1) (n * Q) fun x => n • m x := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  have copies : HasCircuitOfLevel ℓ σ s fun x (p : Fin n × Fin Q) => g x p.2 :=
    easy.copy fun (p, i) => (p.2, i)
  exact of_table (copies.mono s.le_succ) (by simp [← eq, items_eq_sum_singleton, Fintype.sum_prod_type])

@[fun_prop] theorem bind {f : γ → α → Multiset β}
    (hf : IsListed ℓ σ s Q' fun z : γ × α => f z.1 z.2) :
    IsListed ℓ σ (s + 23) (Q * Q') fun x => (m x).bind (f x) := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  obtain ⟨short', few', g', easy', eq'⟩ := hf
  have nested : HasCircuitOfLevel ℓ σ (s + 23) fun x (p : Fin Q × Fin Q') =>
      (g x p.1).elim none fun a => g' (x, a) p.2 := by
    first_order [easy, easy']
  exact of_table nested fun x => by simp only [items_bind (g x) fun a => g' (x, a), eq, eq']

@[fun_prop] theorem map {f : γ → α → β} (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2)
    (short : size β ≤ σ s) : IsListed ℓ σ (s + 27) Q fun x => (m x).map (f x) := by
  obtain ⟨-, few, g, easy, eq⟩ := h
  exact of_table (g := fun x i => (g x i).map (f x)) (by first_order [easy, hf])
    fun x => by rw [← eq, Circuit.items, Circuit.items, Multiset.map_filterMap]

@[fun_prop] theorem filter {_ : ∀ x, DecidablePred (r x)}
    (hr : HasCircuitOfLevel ℓ σ s fun z : γ × α => r z.1 z.2) :
    IsListed ℓ σ (s + 31) Q fun x => (m x).filter (r x) := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  refine of_table (g := fun x i => (g x i).elim none fun a => if r x a then some a else none)
    (by first_order [easy, hr]) fun x => ?_
  simp only [← eq, Circuit.items, Multiset.filter_filterMap]
  congr with i : 1
  cases g x i <;> simp [Option.filter]

@[fun_prop] theorem ite (h' : IsListed ℓ σ s Q' m') {p : γ → Prop} {_ : DecidablePred p}
    (hp : HasCircuitOfLevel ℓ σ s p) :
    IsListed ℓ σ (s + 40) (Q + Q') fun x => if p x then m x else m' x := by
  have both (x) : (if p x then m x else m' x) =
      (m x).filter (fun _ => p x) + (m' x).filter fun _ => ¬p x := by
    by_cases h : p x <;> simp [h]
  simp only [both]
  first_order [h, h', hp]

@[fun_prop] theorem exists_mem (hr : HasCircuitOfLevel ℓ σ s fun z : γ × α => r z.1 z.2) :
    HasCircuitOfLevel ℓ σ (s + 31) fun x => ∃ a ∈ m x, r x a := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  have entries : HasCircuitOfLevel ℓ σ (s + 31) fun x => ∃ i, ∃ a ∈ g x i, r x a := by
    first_order [easy, hr]
  simpa only [Option.mem_def, exists_comm (α := Fin Q), exists_and_right, ← mem_items_iff, eq] using
    entries

@[fun_prop] theorem mem {f : γ → α} (hf : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ (s + 50) fun x => f x ∈ m x := by
  have short := h.size_le
  have found : HasCircuitOfLevel ℓ σ (s + 50) fun x => ∃ a ∈ m x, a = f x := by first_order [h, hf]
  simpa using found

@[fun_prop] theorem sum [AddCommMonoid α]
    (add : HasCircuitOfLevel ℓ σ s fun z : α × α => z.1 + z.2) :
    HasCircuitOfLevel ℓ σ (s + 25) fun x => (m x).sum := by
  obtain ⟨short, few, g, easy, eq⟩ := h
  have loop : HasCircuitOfLevel ℓ σ (s + 25) fun x =>
      (List.finRange Q).foldr (fun i total => (g x i).elim 0 id + total) 0 :=
    .foldr (fun i => by first_order [easy, add]) _ _ (by rw [List.length_finRange]; level)
  refine loop.congr fun x => ?_
  rw [← eq, ← (Circuit.items _).map_id, sum_map_items, Fin.sum_univ_def, List.sum_eq_foldr,
    List.foldr_map]

theorem card_le_places (x) : (m x).card ≤ Q := by
  obtain ⟨g, -, eq⟩ := h.exists_table
  simpa [eq] using card_items_le (g x)

open scoped Fin.CommRing in
@[fun_prop] theorem card_le (n : ℕ) : HasCircuitOfLevel ℓ σ (s + 70) fun x => (m x).card ≤ n := by
  have count (x) : (m x).card = ((m x).map fun _ => (1 : Fin (2 ^ σ s))).sum := by
    have lt : (m x).card < 2 ^ σ s := by grw [h.card_le_places, h.le, ← Nat.lt_two_pow_self]
    simp [Fin.val_natCast, Nat.mod_eq_of_lt lt]
  simp only [count, ← Nat.lt_add_one_iff]
  first_order [h]

@[fun_prop] theorem card_le_card (h' : IsListed ℓ σ s Q' m') :
    HasCircuitOfLevel ℓ σ (s + 90) fun x => (m x).card ≤ (m' x).card := by
  have bounds (x) :
      (m x).card ≤ (m' x).card ↔ ∀ n : Fin (Q' + 1), (m' x).card ≤ n → (m x).card ≤ n :=
    ⟨fun le _ => le.trans, fun all => all ⟨_, Nat.lt_add_one_of_le (h'.card_le_places x)⟩ le_rfl⟩
  have few := h'.le
  simp only [bounds]
  first_order [h, h']

end IsListed

end Circuit
