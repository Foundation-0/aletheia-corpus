import ForMathlib.Circuit.Defs

open Finset
open Fintype (card)

theorem Multiset.map_finsetSum {α β J : Type} (f : α → β) (m : J → Multiset α) (s : Finset J) :
    (∑ j ∈ s, m j).map f = ∑ j ∈ s, (m j).map f :=
  map_sum (mapAddMonoidHom f) ..

namespace Circuit

variable {α β J K : Type} [Fintype J] [Fintype K] {n Q : ℕ}

section RibbonCuttingDef1
variable (x : J → Option α)

def items : Multiset α := univ.1.filterMap x

@[simp] theorem mem_items_iff {a} : a ∈ items x ↔ ∃ j, x j = some a := by
  simp [items]

theorem sum_map_items {M : Type} [AddCommMonoid M] (f : α → M) :
    ((items x).map f).sum = ∑ j, (x j).elim 0 f := by
  rw [items, Multiset.filterMap_eq_bind, Multiset.map_bind, Multiset.sum_bind]
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> simp

theorem items_eq_sum_singleton : items x = ∑ j, (x j).elim 0 ({·}) := by
  rw [← sum_map_items, Multiset.sum_map_singleton]

theorem card_items_le : (items x).card ≤ card J := by
  grw [items, ← coe_toList, Multiset.filterMap_coe, Multiset.coe_card, List.length_filterMap_le]
  simp

theorem items_bind (f : α → K → Option β) :
    (items fun p : J × K => (x p.1).elim none (f · p.2)) = (items x).bind (items <| f ·) := by
  rw [items_eq_sum_singleton, Fintype.sum_prod_type, Multiset.bind, Multiset.join, sum_map_items]
  refine sum_congr rfl fun j _ => ?_
  cases h : x j <;> simp [h, items_eq_sum_singleton]

end RibbonCuttingDef1

theorem items_places {l : List α} (le : l.length ≤ Q) : items (places Q l) = l := by
  induction l generalizing Q with
  | nil => simp [items_eq_sum_singleton]
  | cons a l ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    rw [← Multiset.cons_coe, ← ih (Nat.le_of_succ_le_succ le)]
    simp [items_eq_sum_singleton, Fin.sum_univ_succ, places]

theorem exists_places_eq {y : Fin Q → Option α}
    (last : ∀ p q, p < q → (y q).isSome → (y p).isSome) :
    ∃ l : List α, l.length ≤ Q ∧ places Q l = y := by
  induction Q with
  | zero => exact ⟨[], le_rfl, Subsingleton.elim ..⟩
  | succ Q ih =>
    obtain ⟨l, le, eq⟩ := ih (y := Fin.tail y) fun p q lt => last _ _ (by simpa)
    cases first : y 0 with
    | none =>
      have blank (q : Fin Q) : y q.succ = none := by simpa [first] using last 0 _ q.succ_pos
      exact ⟨[], by simp, .symm (funext (Fin.cases first blank))⟩
    | some a => exact ⟨a :: l, by simpa, funext (Fin.cases first.symm (congrFun eq))⟩

class HasCode (α : Type) where
  BitIndex : Type
  [fintypeBitIndex : Fintype BitIndex]
  [nonempty : Nonempty α]
  code : α → BitIndex → Bool
  code_injective : code.Injective
  exists_code_eq (u) (pairs : ∀ p q, ∃ a, u p = code a p ∧ u q = code a q) : ∃ a, code a = u

attribute [instance_reducible, instance] HasCode.fintypeBitIndex
attribute [instance low] HasCode.nonempty
export HasCode (BitIndex code code_injective exists_code_eq)

def size (α : Type) [HasCode α] : ℕ := card (BitIndex α)

abbrev HasCode.comap [HasCode β] [Nonempty α] (f : α → β) (injective : f.Injective)
    (onto : ∀ b, (∀ p q, ∃ a, code b p = code (f a) p ∧ code b q = code (f a) q) → ∃ a, f a = b) :
    HasCode α where
  BitIndex := BitIndex β
  code := code ∘ f
  code_injective := code_injective.comp injective
  exists_code_eq u pairs := by
    obtain ⟨b, rfl⟩ := exists_code_eq u fun p q => (pairs p q).imp' f fun _ => id
    obtain ⟨a, rfl⟩ := onto b pairs
    exact ⟨a, rfl⟩

instance : HasCode Bool where
  BitIndex := Unit
  code w _ := w
  code_injective _ _ eq := congrFun eq ()
  exists_code_eq u _ := ⟨u (), rfl⟩

noncomputable instance : HasCode Prop :=
  .comap _ Equiv.propEquivBool.injective fun b _ => Equiv.surjective _ b

variable [HasCode α] [HasCode β]

instance : HasCode (α × β) where
  BitIndex := BitIndex α ⊕ BitIndex β
  code x := Sum.elim (code x.1) (code x.2)
  code_injective := by simp [Function.Injective, Sum.elim_eq_iff, code_injective.eq_iff]
  exists_code_eq u pairs := by
    obtain ⟨a, ha : code a = u ∘ .inl⟩ :=
      exists_code_eq _ fun p q => (pairs (.inl p) (.inl q)).imp' Prod.fst fun _ => id
    obtain ⟨b, hb : code b = u ∘ .inr⟩ :=
      exists_code_eq _ fun p q => (pairs (.inr p) (.inr q)).imp' Prod.snd fun _ => id
    exact ⟨(a, b), by simp [ha, hb]⟩

instance : HasCode (J → α) where
  BitIndex := J × BitIndex α
  code x p := code (x p.1) p.2
  code_injective _ _ eq := funext fun j => code_injective (funext (congrFun eq ⟨j, ·⟩))
  exists_code_eq u pairs := by
    have part (j) : ∃ a, code a = (u ⟨j, ·⟩) :=
      exists_code_eq _ fun p q => (pairs (j, p) (j, q)).elim fun x bits => ⟨x j, bits⟩
    choose x hx using part
    exact ⟨x, funext fun p => congrFun (hx p.1) p.2⟩

@[simp] theorem card_bitIndex : card (BitIndex α) = size α := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prop : size Prop = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_pi : size (J → α) = card J * size α := Fintype.card_prod ..

instance (priority := low) instFinite_forMathlib : Finite α := .of_injective code code_injective

noncomputable instance : HasCode (Option α) :=
  .comap (fun o => (o.isSome, o.getD (Classical.arbitrary α)))
    (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨_ | _, a⟩ pairs
    ·
      refine ⟨none, Prod.ext rfl (code_injective (funext fun p => ?_))⟩
      obtain ⟨_ | _, ⟨⟩, bit⟩ := pairs (.inl ()) (.inr p)
      exact bit.symm
    · exact ⟨a, rfl⟩

noncomputable instance : HasCode (α ⊕ β) :=
  .comap (fun x => (x.getLeft?, x.getRight?)) (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨a, b⟩ pairs
    obtain ⟨e, left : a.isSome = e.getLeft?.isSome, right : b.isSome = e.getRight?.isSome⟩ :=
      pairs (.inl (.inl ())) (.inr (.inl ()))
    cases a <;> cases b <;> cases e <;> simp_all

instance : HasCode (Fin (2 ^ n)) where
  BitIndex := Fin n
  code a i := a.1.testBit i
  code_injective a b eq := by
    simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt, Fin.val_inj] using congrArg Nat.ofBits eq
  exists_code_eq u _ := ⟨Fin.ofBits u, by ext; simp⟩

instance {α : Type} [Nonempty α] : Nonempty (ShortList α) :=
  ⟨[Classical.arbitrary α], by simp⟩

noncomputable instance : HasCode (ShortList α) := .comap _ ShortList.injective fun y pairs => by
  have two (i j : Fin 4) : ∃ l : ShortList α,
      (y i).isSome = l.1[i.1]?.isSome ∧ (y j).isSome = l.1[j.1]?.isSome :=
    pairs (i, .inl ()) (j, .inl ())
  obtain ⟨l, le, rfl⟩ := exists_places_eq (y := y) fun i j _ => by
    obtain ⟨l, hi, hj⟩ := two i j
    simp only [hi, hj, isSome_getElem?]
    omega
  obtain ⟨l', first, -⟩ := two 0 0
  exact ⟨⟨l, fun empty => by simp [empty, l'.ne_nil] at first, le⟩, rfl⟩

variable (α) in
noncomputable abbrev codeOrder : LinearOrder α :=
  .lift' (fun a => toLex (code a ∘ (Fintype.equivFinOfCardEq card_bitIndex).symm))
    ((Equiv.surjective _).injective_comp_right.comp code_injective)

@[simp] theorem size_option : size (Option α) = 1 + size α := size_prod (α := Bool)
@[simp] theorem size_sum : size (α ⊕ β) = size (Option α) + size (Option β) := size_prod
@[simp] theorem size_shortList : size (ShortList α) = 4 * size (Option α) := size_pi
@[simp] theorem size_fin_two_pow : size (Fin (2 ^ n)) = n := Fintype.card_fin n

attribute [irreducible] size

end Circuit
