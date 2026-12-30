import ForMathlib.Circuit.Basic

open Finset
open Fintype (card)

namespace Circuit

theorem imp_iff_not_and {p q : Prop} : (p → q) ↔ ¬(p ∧ ¬q) := by simp

theorem forall_iff_not_exists {α : Type} {p : α → Prop} : (∀ a, p a) ↔ ¬∃ a, ¬p a := by simp

theorem exists_mem_iff_elim {α : Type} {o : Option α} {p} : (∃ a ∈ o, p a) ↔ o.elim False p := by
  cases o <;> simp

section
variable {α β δ : Type} [HasCode β] (f : α → δ) (g : β → δ)

theorem optionElim_eq_ite (o : Option β) (d : δ) :
    o.elim d g = if o.isSome then g (o.getD (Classical.arbitrary β)) else d := by
  cases o <;> rfl

theorem optionMap_eq_elim (o : Option α) : o.map f = o.elim none (some ∘ f) := by cases o <;> rfl

theorem sumElim_eq_elim : Sum.elim f g =
    fun e => e.getLeft?.elim (g (e.getRight?.getD (Classical.arbitrary β))) f :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

end

macro "level" : tactic => `(tactic| repeat' first
  | with_reducible first
    | (apply GrowthScale.le_size_of_level_le
       first | assumption | exact le_rfl
       first | decide | omega)
    | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro
    | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega))
  | rw [size_prod] | rw [size_pi] | rw [size_option] | rw [size_sum] | rw [size_shortList]
  | rw [size_fin_two_pow]
  | simp only [size_bool, size_prop, card_bitIndex, card_univ, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_sum]
  | with_reducible first
    | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl
    | decide | omega)

macro (name := firstOrder) "first_order" : tactic => `(tactic| (
  try simp +zetaDelta only [imp_iff_not_and, forall_iff_not_exists, ne_eq, not_not, exists_mem_iff_elim,
    optionElim_eq_ite, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq]
  fun_prop (disch := level)))

@[inherit_doc firstOrder]
macro "first_order" " [" hs:term,* "]" : tactic => `(tactic| (
  $[have := ($hs).mono]*
  first_order))

variable {α β γ δ J M : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode δ] [HasCode M] [Fintype J]
  {ℓ s : ℕ} {σ : GrowthScale}

namespace HasCircuitOfLevel

theorem table₂ (c : α → β → δ) {f : γ → α} {g : γ → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) (short : size α + size β ≤ 8 := by simp) :
    HasCircuitOfLevel ℓ σ (s + 2) fun x => c (f x) (g x) :=
  (table c.uncurry (by grind [size_prod])).comp (hf.prodMk hg)

section
variable {p q : γ → Prop} (hp : HasCircuitOfLevel ℓ σ s p) (hq : HasCircuitOfLevel ℓ σ s q)
include hp

@[fun_prop] theorem not : HasCircuitOfLevel ℓ σ (s + 2) fun x => ¬p x := table₂ (fun a _ => ¬a) hp hp

include hq

@[fun_prop] theorem and : HasCircuitOfLevel ℓ σ (s + 2) fun x => p x ∧ q x := table₂ And hp hq

@[fun_prop] theorem or : HasCircuitOfLevel ℓ σ (s + 2) fun x => p x ∨ q x := table₂ Or hp hq

end

@[fun_prop] theorem any {r : γ → J → Prop} (h : ∀ j, HasCircuitOfLevel ℓ σ s (r · j))
    (few : card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 10) fun x => ∃ j, r x j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun x => univ.toList.foldr (r x · ∨ ·) False :=
    foldr (fun j => by first_order [h j]) _ _ (by rw [length_toList]; level)
  have value (x) (l : List J) : l.foldr (r x · ∨ ·) False ↔ ∃ j ∈ l, r x j := by
    induction l <;> simp [*]
  simpa [value] using loop

section
variable {f g : γ → α} (hf : HasCircuitOfLevel ℓ σ s f) (hg : HasCircuitOfLevel ℓ σ s g) (short : size α ≤ σ s)
include hf

@[fun_prop] theorem bit (i) : HasCircuitOfLevel ℓ σ s fun x => HasCode.code (f x) i :=
  hf.copy fun _ => i

include hg short

@[fun_prop] theorem eq : HasCircuitOfLevel ℓ σ (s + 14) fun x => f x = g x := by
  have same : HasCircuitOfLevel ℓ σ (s + 14) fun x => ¬∃ i, HasCode.code (f x) i ≠ HasCode.code (g x) i :=
    (any (fun i => table₂ Ne (hf.bit i) (hg.bit i)) (by level)).not
  simpa [← funext_iff, code_injective.eq_iff] using same

@[fun_prop] theorem ite {p : γ → Prop} {_ : DecidablePred p} (hp : HasCircuitOfLevel ℓ σ s p) :
    HasCircuitOfLevel ℓ σ (s + 4) fun x => if p x then f x else g x := by
  classical
  refine of_bits (fun i => ?_) (by level)
  convert table₂ (fun a b => if a then b.1 else b.2) (hp.mono s.le_succ) ((hf.bit i).prodMk (hg.bit i)) using 2
  split_ifs <;> rfl

end

theorem codeOrder_lt (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 50) fun z : α × α => (codeOrder α).lt z.1 z.2 := by
  let e := (Fintype.equivFinOfCardEq (card_bitIndex (α := α))).symm
  have lt_iff (a b : α) : (codeOrder α).lt a b ↔
      ∃ i, (∀ j < i, code a (e j) = code b (e j)) ∧ code a (e i) < code b (e i) := .rfl
  simp only [lt_iff, Bool.lt_iff]
  first_order

@[fun_prop] theorem some : HasCircuitOfLevel ℓ σ (s + 1) (some : α → Option α) := (const true).prodMk id

@[fun_prop] theorem isSome : HasCircuitOfLevel ℓ σ s (Option.isSome : Option α → Bool) := id.copy Sum.inl

@[fun_prop] theorem getD :
    HasCircuitOfLevel ℓ σ s fun o : Option α => o.getD (Classical.arbitrary α) := id.copy Sum.inr

@[fun_prop] theorem inl : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inl : α → α ⊕ β) := some.prodMk (const none)

@[fun_prop] theorem inr : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inr : β → α ⊕ β) := (const none).prodMk some

@[fun_prop] theorem getLeft? : HasCircuitOfLevel ℓ σ s (Sum.getLeft? : α ⊕ β → _) := id.copy Sum.inl

@[fun_prop] theorem getRight? : HasCircuitOfLevel ℓ σ s (Sum.getRight? : α ⊕ β → _) := id.copy Sum.inr

variable {l : γ → ShortList α} (hl : HasCircuitOfLevel ℓ σ s l)
include hl

@[fun_prop] theorem getElem? (i : ℕ) : HasCircuitOfLevel ℓ σ s fun x => (l x).1[i]? := by
  obtain low | high := lt_or_ge i 4
  · exact hl.copy (⟨i, low⟩, ·)
  · exact (const none).congr fun x => List.getElem?_eq_none ((l x).length_le.trans high)

@[fun_prop] theorem shortList_map {f : γ → α → β}
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 25) fun x => (l x).map (f x) := by
  change HasCircuitOfLevel ℓ σ _ fun x (i : Fin 4) => ((l x).1.map (f x))[i.1]?
  simp only [List.getElem?_map]
  first_order [hl, hf]

end HasCircuitOfLevel

end Circuit
