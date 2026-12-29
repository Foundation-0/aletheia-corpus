/-!
# Algebra used by the library

Commutative rings with an involution, finite index types, finite sums and matrices. Everything is
stated for core Lean only. Proofs avoid `omega`, `ac_rfl` and `grind`, which use the axiom of choice.
-/

namespace QldpcKunneth

/-! ## Structures -/

/-- A commutative monoid written additively. -/
class AddMon (V : Type) extends Add V, Zero V where
  add_assoc : ∀ a b c : V, a + b + c = a + (b + c)
  add_comm : ∀ a b : V, a + b = b + a
  zero_add : ∀ a : V, 0 + a = a

/-- Every element is its own negative. An additive monoid with this property is a vector space over
the field with two elements. -/
class Char2 (V : Type) [AddMon V] : Prop where
  add_self : ∀ a : V, a + a = 0

/-- A commutative ring with an involution. -/
class StarCommRing (R : Type) extends AddMon R, Mul R, One R, Neg R where
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  star : R → R
  star_star : ∀ a : R, star (star a) = a
  star_add : ∀ a b : R, star (a + b) = star a + star b
  star_mul : ∀ a b : R, star (a * b) = star a * star b

export AddMon (add_assoc add_comm zero_add)
export Char2 (add_self)
export StarCommRing (star star_star star_add star_mul)

section AddMon
variable {V : Type} [AddMon V]

theorem add_zero (a : V) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_left_comm (a b c : V) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_swap (a b c d : V) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_assoc, add_left_comm b c d]

theorem add_right_cancel_neg {a b c n : V} (hn : c + n = 0) (h : a + c = b + c) : a = b := by
  have h2 : a + c + n = b + c + n := by rw [h]
  rwa [add_assoc, add_assoc, hn, add_zero, add_zero] at h2

variable [Char2 V]

theorem add_self_left (a b : V) : a + (a + b) = b := by rw [← add_assoc, add_self, zero_add]

theorem add_self_right (a b : V) : a + b + b = a := by rw [add_assoc, add_self, add_zero]

theorem eq_of_add_eq_zero {a b : V} (h : a + b = 0) : a = b := by
  rw [← add_self_right a b, h, zero_add]

theorem add_eq_zero_iff {a b : V} : a + b = 0 ↔ a = b :=
  ⟨eq_of_add_eq_zero, fun h => by rw [h, add_self]⟩

theorem add_eq_iff {a b c : V} : a + b = c ↔ a = c + b :=
  ⟨fun h => by rw [← h, add_self_right], fun h => by rw [h, add_self_right]⟩

end AddMon

/-- Prove an identity between sums in characteristic two. -/
macro "xor_ring" : tactic =>
  `(tactic| simp only [add_assoc, add_left_comm, add_comm, add_self, add_self_left, add_zero,
      zero_add])

section Ring
variable {R : Type} [StarCommRing R]

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := StarCommRing.mul_assoc a b c
theorem mul_comm (a b : R) : a * b = b * a := StarCommRing.mul_comm a b
theorem one_mul (a : R) : 1 * a = a := StarCommRing.one_mul a
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c := StarCommRing.mul_add a b c
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem add_neg (a : R) : a + -a = 0 := StarCommRing.add_neg a

theorem mul_zero (a : R) : a * 0 = 0 := by
  refine add_right_cancel_neg (add_neg (a * 0)) ?_
  rw [← mul_add, zero_add, zero_add]

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  refine add_right_cancel_neg (add_neg (a * b)) ?_
  rw [← mul_add, add_comm (-b), add_neg, mul_zero, add_comm, add_neg]

theorem star_zero : star (0 : R) = 0 := by
  refine add_right_cancel_neg (add_neg (star (0 : R))) ?_
  rw [← star_add, zero_add, zero_add]

theorem star_one : star (1 : R) = 1 := by
  have h : star (star (1 : R) * 1) = star (star (1 : R)) := by rw [mul_one]
  rw [star_mul, star_star, one_mul] at h
  exact h

theorem star_neg (a : R) : star (-a) = -star a := by
  refine add_right_cancel_neg (add_neg (star a)) ?_
  rw [← star_add, add_comm (-a), add_neg, star_zero, add_comm, add_neg]

theorem neg_eq [Char2 R] (a : R) : -a = a := by
  refine add_right_cancel_neg (add_neg a) ?_
  rw [add_comm, add_neg, add_self]

end Ring

theorem sub_of_add {a b c : Nat} (h : a + b = c) : c - b = a := by
  rw [← h, Nat.add_sub_cancel]

theorem sub_of_add_left {a b c : Nat} (h : a + b = c) : c - a = b := by
  rw [← h, Nat.add_sub_cancel_left]

/-! ## The field with two elements -/

instance : StarCommRing Bool where
  add := Bool.xor
  zero := false
  mul := Bool.and
  one := true
  neg := id
  star := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  star_star := fun _ => rfl
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => rfl

instance : Char2 Bool := ⟨by decide⟩

/-! ## Function and product spaces -/

instance piAddMon {ι V : Type} [AddMon V] : AddMon (ι → V) where
  add f g := fun i => f i + g i
  zero := fun _ => 0
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  add_comm _ _ := funext fun _ => add_comm _ _
  zero_add _ := funext fun _ => zero_add _

instance {ι V : Type} [AddMon V] [Char2 V] : Char2 (ι → V) := ⟨fun _ => funext fun _ => add_self _⟩

theorem pi_add {ι V : Type} [AddMon V] (f g : ι → V) (i : ι) : (f + g) i = f i + g i := rfl
theorem pi_zero {ι V : Type} [AddMon V] (i : ι) : (0 : ι → V) i = 0 := rfl

instance prodAddMon {U V : Type} [AddMon U] [AddMon V] : AddMon (U × V) where
  add x y := (x.1 + y.1, x.2 + y.2)
  zero := (0, 0)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)

instance {U V : Type} [AddMon U] [AddMon V] [Char2 U] [Char2 V] : Char2 (U × V) :=
  ⟨fun _ => Prod.ext (add_self _) (add_self _)⟩

/-- A map that preserves sums. Over the field with two elements this is the same as linear. -/
structure IsAdd {U V : Type} [AddMon U] [AddMon V] (f : U → V) : Prop where
  map_add : ∀ x y, f (x + y) = f x + f y
  map_zero : f 0 = 0

theorem IsAdd.of_add {U V : Type} [AddMon U] [AddMon V] [Char2 V] {f : U → V}
    (h : ∀ x y, f (x + y) = f x + f y) : IsAdd f :=
  ⟨h, by have := h 0 0; rw [zero_add] at this; rw [this, add_self]⟩

/-! ## Finite index types -/

/-- A type with an explicit duplicate-free list of all its elements. -/
class FinType (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems
  eqDec : DecidableEq α

instance (priority := low) {α : Type} [h : FinType α] : DecidableEq α := h.eqDec

/-- The number of elements of a finite index type. -/
def card (α : Type) [FinType α] : Nat := (FinType.elems : List α).length

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map hf h.2⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact h.1 (hf _ _ hba ▸ hb)

theorem nodup_append {α : Type} : ∀ {l m : List α}, l.Nodup → m.Nodup → (∀ x, x ∈ l → x ∉ m) →
    (l ++ m).Nodup
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, h => by
    have hl := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_append hl.2 hm fun x hx =>
      h x (List.mem_cons_of_mem _ hx)⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hl.1 ha
    · exact h a List.mem_cons_self ha

/-- All elements of `Fin n` in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem finList_nodup : ∀ n, (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map (fun _ _ => Fin.succ_inj.mp) (finList_nodup n)⟩
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero b hb

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, ⟨i + 1, h⟩ =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, mem_finList _, rfl⟩)

theorem length_finList : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by rw [finList, List.length_cons, List.length_map, length_finList n]

instance (n : Nat) : FinType (Fin n) := ⟨finList n, finList_nodup n, mem_finList, inferInstance⟩

instance : FinType Unit := ⟨[()], by decide, fun _ => List.mem_cons_self, inferInstance⟩

/-- All pairs, listed with the first coordinate varying slowest. -/
def pairs {α β : Type} (m : List β) : List α → List (α × β)
  | [] => []
  | a :: l => m.map (fun b => (a, b)) ++ pairs m l

theorem mem_pairs {α β : Type} {m : List β} {a : α} {b : β} : ∀ {l : List α},
    (a, b) ∈ pairs m l ↔ a ∈ l ∧ b ∈ m
  | [] => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 List.not_mem_nil⟩
  | c :: l => by
    rw [pairs, List.mem_append, List.mem_map, List.mem_cons, mem_pairs (l := l)]
    constructor
    · rintro (⟨d, hd, he⟩ | h)
      · cases he; exact ⟨Or.inl rfl, hd⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨rfl | h, hb⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨h, hb⟩

theorem pairs_nodup {α β : Type} {m : List β} (hm : m.Nodup) : ∀ {l : List α}, l.Nodup →
    (pairs m l).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h := List.nodup_cons.mp h
    refine nodup_append (nodup_map (fun _ _ e => (Prod.mk.inj e).2) hm) (pairs_nodup hm h.2) ?_
    rintro ⟨x, y⟩ hx hy
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
    cases hb
    exact h.1 (mem_pairs.mp hy).1

theorem length_pairs {α β : Type} (m : List β) : ∀ l : List α,
    (pairs m l).length = l.length * m.length
  | [] => (Nat.zero_mul _).symm
  | a :: l => by
    rw [pairs, List.length_append, List.length_map, length_pairs m l, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

instance {α β : Type} [ha : FinType α] [hb : FinType β] : FinType (α × β) where
  elems := pairs hb.elems ha.elems
  nodup := pairs_nodup hb.nodup ha.nodup
  complete := fun ⟨a, b⟩ => mem_pairs.mpr ⟨ha.complete a, hb.complete b⟩
  eqDec := inferInstance

instance {α β : Type} [ha : FinType α] [hb : FinType β] : FinType (α ⊕ β) where
  elems := ha.elems.map Sum.inl ++ hb.elems.map Sum.inr
  nodup := nodup_append (nodup_map (fun _ _ => Sum.inl.inj) ha.nodup)
    (nodup_map (fun _ _ => Sum.inr.inj) hb.nodup) (by
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
      exact nomatch hb)
  complete := fun x => List.mem_append.mpr (match x with
    | .inl a => Or.inl (List.mem_map.mpr ⟨a, ha.complete a, rfl⟩)
    | .inr b => Or.inr (List.mem_map.mpr ⟨b, hb.complete b, rfl⟩))
  eqDec := inferInstance

theorem card_fin (n : Nat) : card (Fin n) = n := length_finList n
theorem card_unit : card Unit = 1 := rfl
theorem card_prod {α β : Type} [FinType α] [FinType β] : card (α × β) = card α * card β :=
  length_pairs _ _
theorem card_sum {α β : Type} [FinType α] [FinType β] : card (α ⊕ β) = card α + card β := by
  show (_ ++ _ : List _).length = _
  rw [List.length_append, List.length_map, List.length_map]; rfl

/-! ## Finite sums -/

/-- The sum of `f` over a list. -/
def listSum {α V : Type} [AddMon V] (f : α → V) : List α → V
  | [] => 0
  | a :: l => f a + listSum f l

/-- The sum of `f` over a finite index type. -/
def sum {α V : Type} [FinType α] [AddMon V] (f : α → V) : V := listSum f FinType.elems

section Sum
variable {α β V W : Type} [AddMon V] [AddMon W]

theorem listSum_congr {f g : α → V} : ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) →
    listSum f l = listSum g l
  | [], _ => rfl
  | a :: l, h => by
    rw [listSum, listSum, h a List.mem_cons_self,
      listSum_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem listSum_zero : ∀ l : List α, listSum (fun _ => (0 : V)) l = 0
  | [] => rfl
  | _ :: l => by rw [listSum, listSum_zero l, zero_add]

theorem listSum_add (f g : α → V) : ∀ l : List α,
    listSum (fun x => f x + g x) l = listSum f l + listSum g l
  | [] => (zero_add _).symm
  | _ :: l => by rw [listSum, listSum, listSum, listSum_add f g l, add_swap]

theorem listSum_map {h : V → W} (hh : IsAdd h) (f : α → V) : ∀ l : List α,
    h (listSum f l) = listSum (fun x => h (f x)) l
  | [] => hh.map_zero
  | _ :: l => by rw [listSum, listSum, hh.map_add, listSum_map hh f l]

theorem listSum_append (f : α → V) : ∀ l m : List α,
    listSum f (l ++ m) = listSum f l + listSum f m
  | [], _ => (zero_add _).symm
  | a :: l, m => by rw [List.cons_append, listSum, listSum, listSum_append f l m, add_assoc]

theorem listSum_list_map (g : β → α) (f : α → V) : ∀ l : List β,
    listSum f (l.map g) = listSum (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, listSum, listSum, listSum_list_map g f l]

theorem listSum_comm (f : α → β → V) (m : List β) : ∀ l : List α,
    listSum (fun a => listSum (f a) m) l = listSum (fun b => listSum (fun a => f a b) l) m
  | [] => (listSum_zero m).symm
  | a :: l => by simp only [listSum, listSum_comm f m l, listSum_add]

theorem listSum_single {f : α → V} {a : α} (h : ∀ x, x ≠ a → f x = 0) : ∀ {l : List α},
    l.Nodup → a ∈ l → listSum f l = f a
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: l, hn, ha => by
    have hn := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [listSum, listSum_congr (g := fun _ => 0), listSum_zero, add_zero]
      exact fun x hx => h x fun e => hn.1 (e ▸ hx)
    · rw [listSum, listSum_single h hn.2 ha, h b fun e => hn.1 (e ▸ ha), zero_add]

variable [FinType α] [FinType β]

theorem sum_congr {f g : α → V} (h : ∀ x, f x = g x) : sum f = sum g :=
  listSum_congr fun x _ => h x
theorem sum_zero : sum (fun _ : α => (0 : V)) = 0 := listSum_zero _
theorem sum_add (f g : α → V) : sum (fun x => f x + g x) = sum f + sum g := listSum_add f g _
theorem map_sum {h : V → W} (hh : IsAdd h) (f : α → V) : h (sum f) = sum fun x => h (f x) :=
  listSum_map hh f _
theorem sum_comm (f : α → β → V) : sum (fun a => sum (f a)) = sum fun b => sum fun a => f a b :=
  listSum_comm f _ _
theorem sum_single (f : α → V) (a : α) (h : ∀ x, x ≠ a → f x = 0) : sum f = f a :=
  listSum_single h FinType.nodup (FinType.complete a)

theorem sum_sumType (f : α ⊕ β → V) :
    sum f = sum (fun a => f (.inl a)) + sum fun b => f (.inr b) := by
  show listSum f (_ ++ _) = _
  rw [listSum_append, listSum_list_map, listSum_list_map]; rfl

omit [FinType α] [FinType β] in
theorem listSum_pairs (f : α × β → V) (m : List β) : ∀ l : List α,
    listSum f (pairs m l) = listSum (fun a => listSum (fun b => f (a, b)) m) l
  | [] => rfl
  | a :: l => by rw [pairs, listSum_append, listSum_list_map, listSum_pairs f m l, listSum]

theorem sum_prod (f : α × β → V) : sum f = sum fun a => sum fun b => f (a, b) :=
  listSum_pairs f _ _

theorem sum_apply {ι : Type} (f : α → ι → V) (i : ι) : sum f i = sum fun a => f a i :=
  map_sum (h := fun g : ι → V => g i) ⟨fun _ _ => rfl, rfl⟩ f

end Sum

section RingSum
variable {R α : Type} [StarCommRing R] [FinType α]

theorem mul_sum (c : R) (f : α → R) : c * sum f = sum fun x => c * f x :=
  map_sum (h := fun y => c * y) ⟨fun _ _ => mul_add _ _ _, mul_zero _⟩ f
theorem sum_mul (c : R) (f : α → R) : sum f * c = sum fun x => f x * c :=
  map_sum (h := fun y => y * c) ⟨fun _ _ => add_mul _ _ _, zero_mul _⟩ f
theorem star_sum (f : α → R) : star (sum f) = sum fun x => star (f x) :=
  map_sum (h := star) ⟨star_add, star_zero⟩ f

/-- The Kronecker delta. -/
def delta (i j : α) : R := if i = j then 1 else 0

theorem delta_self (i : α) : (delta i i : R) = 1 := by simp only [delta, ↓reduceIte]
theorem delta_ne {i j : α} (h : i ≠ j) : (delta i j : R) = 0 := by
  simp only [delta, eq_false h, ↓reduceIte]
theorem delta_comm (i j : α) : (delta i j : R) = delta j i := by
  by_cases h : i = j
  · rw [h]
  · rw [delta_ne h, delta_ne (Ne.symm h)]
theorem star_delta (i j : α) : star (delta i j : R) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, star_one]
  · rw [delta_ne h, star_zero]

theorem sum_delta_mul (i : α) (f : α → R) : sum (fun x => delta i x * f x) = f i := by
  rw [sum_single _ i fun x hx => by rw [delta_ne (Ne.symm hx), zero_mul], delta_self, one_mul]
theorem sum_mul_delta (i : α) (f : α → R) : sum (fun x => f x * delta x i) = f i := by
  rw [sum_single _ i fun x hx => by rw [delta_ne hx, mul_zero], delta_self, mul_one]

end RingSum

/-! ## Matrices -/

/-- A matrix with rows indexed by `ι` and columns indexed by `κ`. -/
abbrev Matrix (ι κ R : Type) := ι → κ → R

section Matrix
variable {R ι κ μ : Type} [StarCommRing R] [FinType κ]

/-- The transpose. -/
def transpose (M : Matrix ι κ R) : Matrix κ ι R := fun j i => M i j

/-- The conjugate transpose: transpose and apply the involution to every entry. -/
def adjoint (M : Matrix ι κ R) : Matrix κ ι R := fun j i => star (M i j)

/-- The matrix product. -/
def mulMat (M : Matrix ι κ R) (N : Matrix κ μ R) : Matrix ι μ R :=
  fun i k => sum fun j => M i j * N j k

/-- The product of a matrix and a column vector. -/
def mulVec (M : Matrix ι κ R) (v : κ → R) : ι → R := fun i => sum fun j => M i j * v j

theorem mulVec_isAdd (M : Matrix ι κ R) : IsAdd (mulVec M) where
  map_add x y := funext fun i => by
    show sum (fun j => M i j * (x j + y j)) = _
    simp only [mul_add, sum_add]; rfl
  map_zero := funext fun i => by
    show sum (fun j => M i j * 0) = _
    simp only [mul_zero, sum_zero]; rfl

theorem mulVec_mulVec [FinType μ] (M : Matrix ι κ R) (N : Matrix κ μ R) (v : μ → R) :
    mulVec M (mulVec N v) = mulVec (mulMat M N) v := funext fun i => by
  simp only [mulVec, mulMat, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr fun _ => sum_congr fun _ => (mul_assoc _ _ _).symm

omit [FinType κ] in
theorem adjoint_adjoint (M : Matrix ι κ R) : adjoint (adjoint M) = M :=
  funext fun _ => funext fun _ => star_star _

end Matrix

end QldpcKunneth



/-!
# Dimension and rank over the field with two elements

Subspaces are predicates. A basis is a list in which no vector is a combination of the later ones.
The rank of a matrix counts the columns that are not combinations of the later columns.
-/

namespace QldpcKunneth

section Span
variable {V W : Type} [AddMon V] [Char2 V] [AddMon W] [Char2 W]

/-- `Span l x` says that `x` is a sum of some of the vectors in `l`. -/
def Span : List V → V → Prop
  | [], x => x = 0
  | b :: l, x => Span l x ∨ Span l (x + b)

/-- No vector of the list is a combination of the later ones. -/
def Indep : List V → Prop
  | [] => True
  | b :: l => ¬Span l b ∧ Indep l

/-- `S` has a basis of `d` vectors. -/
def HasDim (S : V → Prop) (d : Nat) : Prop :=
  ∃ l : List V, l.length = d ∧ Indep l ∧ ∀ x, S x ↔ Span l x

omit [Char2 V] in
theorem span_zero : ∀ l : List V, Span l 0
  | [] => rfl
  | _ :: l => Or.inl (span_zero l)

theorem span_add : ∀ {l : List V} {x y : V}, Span l x → Span l y → Span l (x + y)
  | [], x, y, hx, hy => by rw [show x = 0 from hx, show y = 0 from hy]; exact zero_add 0
  | b :: l, x, y, hx, hy => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (span_add hx hy)
    · exact Or.inr (by have := span_add hx hy; rwa [← add_assoc] at this)
    · refine Or.inr ?_
      have := span_add hx hy
      rwa [add_assoc, add_comm b y, ← add_assoc] at this
    · refine Or.inl ?_
      have := span_add hx hy
      rwa [add_swap, add_self, add_zero] at this

theorem span_head (b : V) (l : List V) : Span (b :: l) b :=
  Or.inr (by rw [add_self]; exact span_zero l)

theorem span_of_mem : ∀ {l : List V} {x : V}, x ∈ l → Span l x
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact span_head _ _
    · exact Or.inl (span_of_mem h)

/-- The span is the least set closed under sums that contains the list. -/
theorem span_least {S : V → Prop} (h0 : S 0) (ha : ∀ x y, S x → S y → S (x + y)) :
    ∀ {l : List V}, (∀ x, x ∈ l → S x) → ∀ x, Span l x → S x
  | [], _, x, hx => by rw [show x = 0 from hx]; exact h0
  | b :: l, h, x, hx => by
    have ih := span_least h0 ha (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases hx with hx | hx
    · exact ih x hx
    · have := ha _ _ (ih _ hx) (h b List.mem_cons_self)
      rwa [add_self_right] at this

theorem span_mono {l m : List V} (h : ∀ x, x ∈ l → Span m x) : ∀ x, Span l x → Span m x :=
  span_least (span_zero m) (fun _ _ => span_add) h

omit [Char2 V] in
theorem span_append_right (l : List V) : ∀ {m : List V} {x : V}, Span l x → Span (m ++ l) x
  | [], _, h => h
  | _ :: _, _, h => Or.inl (span_append_right l h)

theorem span_append_left {m l : List V} {x : V} (h : Span l x) : Span (l ++ m) x :=
  span_mono (fun _ hy => span_of_mem (List.mem_append_left m hy)) x h

theorem span_append : ∀ {l m : List V} {x : V},
    Span (l ++ m) x ↔ ∃ y, Span m y ∧ Span l (x + y)
  | [], m, x => ⟨fun h => ⟨x, h, add_self x⟩, fun ⟨y, hy, h⟩ => eq_of_add_eq_zero h ▸ hy⟩
  | b :: l, m, x => by
    constructor
    · rintro (h | h)
      · obtain ⟨y, hy, h⟩ := span_append.mp h
        exact ⟨y, hy, Or.inl h⟩
      · obtain ⟨y, hy, h⟩ := span_append.mp h
        exact ⟨y, hy, Or.inr (by rwa [add_assoc, add_comm b y, ← add_assoc] at h)⟩
    · rintro ⟨y, hy, h | h⟩
      · exact Or.inl (span_append.mpr ⟨y, hy, h⟩)
      · exact Or.inr (span_append.mpr ⟨y, hy, by rwa [add_assoc, add_comm b y, ← add_assoc]⟩)

/-! ### Exchange -/

/-- A vector of the span of `cs ++ bs` outside the span of `bs` can replace one entry of `cs`. -/
theorem exchange (b : V) (bs : List V) : ∀ cs : List V, Span (cs ++ bs) b → ¬Span bs b →
    ∃ ds : List V, cs.length = ds.length + 1 ∧
      ∀ x, Span (cs ++ bs) x ↔ Span (ds ++ b :: bs) x
  | [], h, hn => absurd h hn
  | c :: cs, h, hn => by
    rcases h with h | h
    · obtain ⟨ds, hl, hs⟩ := exchange b bs cs h hn
      refine ⟨c :: ds, by rw [List.length_cons, List.length_cons, hl], fun x => ?_⟩
      exact or_congr (hs x) (hs (x + c))
    · refine ⟨cs, List.length_cons, fun x => ⟨?_, ?_⟩⟩
      · have hc : Span (cs ++ b :: bs) c := by
          have h1 : Span (cs ++ b :: bs) (b + c) := span_mono (fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact span_of_mem (List.mem_append_left _ hy)
            · exact span_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hy))) _ h
          have h2 : Span (cs ++ b :: bs) b :=
            span_of_mem (List.mem_append_right _ List.mem_cons_self)
          have := span_add h2 h1
          rwa [add_self_left] at this
        refine span_mono (fun y hy => ?_) x
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hc
        · rcases List.mem_append.mp hy with hy | hy
          · exact span_of_mem (List.mem_append_left _ hy)
          · exact span_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      · refine span_mono (fun y hy => ?_) x
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl (span_of_mem (List.mem_append_left _ hy))
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr h
          · exact Or.inl (span_of_mem (List.mem_append_right _ hy))

/-- An independent list inside a span extends to a spanning list of the original length. -/
theorem steinitz (cs : List V) : ∀ bs : List V, Indep bs → (∀ x, x ∈ bs → Span cs x) →
    ∃ ds : List V, cs.length = ds.length + bs.length ∧ ∀ x, Span cs x ↔ Span (ds ++ bs) x
  | [], _, _ => ⟨cs, rfl, fun x => by rw [List.append_nil]⟩
  | b :: bs, hi, hs => by
    obtain ⟨ds, hl, h⟩ := steinitz cs bs hi.2 fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, hl2, h2⟩ := exchange b bs ds ((h b).mp (hs b List.mem_cons_self)) hi.1
    exact ⟨es, by rw [hl, hl2, List.length_cons, Nat.add_right_comm, Nat.add_assoc],
      fun x => (h x).trans (h2 x)⟩

theorem indep_length_le {bs cs : List V} (hi : Indep bs) (hs : ∀ x, x ∈ bs → Span cs x) :
    bs.length ≤ cs.length := by
  obtain ⟨ds, hl, _⟩ := steinitz cs bs hi hs
  rw [hl]; exact Nat.le_add_left _ _

/-- The dimension of a subspace is unique. -/
theorem HasDim.unique {S : V → Prop} {a b : Nat} (ha : HasDim S a) (hb : HasDim S b) : a = b := by
  obtain ⟨l, rfl, hl, hls⟩ := ha
  obtain ⟨m, rfl, hm, hms⟩ := hb
  exact Nat.le_antisymm
    (indep_length_le hl fun x hx => (hms x).mp ((hls x).mpr (span_of_mem hx)))
    (indep_length_le hm fun x hx => (hls x).mp ((hms x).mpr (span_of_mem hx)))

omit [Char2 V] in
theorem HasDim.congr {S T : V → Prop} {d : Nat} (h : HasDim S d) (hst : ∀ x, S x ↔ T x) :
    HasDim T d := by
  obtain ⟨l, hl, hi, hs⟩ := h
  exact ⟨l, hl, hi, fun x => (hst x).symm.trans (hs x)⟩

theorem HasDim.le {S T : V → Prop} {a b : Nat} (hS : HasDim S a) (hT : HasDim T b)
    (h : ∀ x, S x → T x) : a ≤ b := by
  obtain ⟨l, rfl, hl, hls⟩ := hS
  obtain ⟨m, rfl, _, hms⟩ := hT
  exact indep_length_le hl fun x hx => (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))

/-- Spaces of the same dimension, one inside the other, are equal. -/
theorem HasDim.eq_of_le {S T : V → Prop} {d : Nat} (hS : HasDim S d) (hT : HasDim T d)
    (h : ∀ x, S x → T x) : ∀ x, T x → S x := by
  obtain ⟨l, hld, hl, hls⟩ := hS
  obtain ⟨m, hmd, _, hms⟩ := hT
  obtain ⟨ds, hlen, hs⟩ := steinitz m l hl fun x hx => (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))
  have h0 : ds = [] := by
    refine List.length_eq_zero_iff.mp ?_
    rw [hld, hmd] at hlen
    exact (Nat.add_right_cancel (n := 0) (by rw [Nat.zero_add]; exact hlen)).symm
  intro x hx
  have := (hs x).mp ((hms x).mp hx)
  rw [h0] at this
  exact (hls x).mpr this

/-! ### Quotients -/

/-- The quotient of `S` by `T` has dimension `k`: there are `k` elements of `S`, none a combination
of the later ones modulo `T`, and together with `T` they span `S`. -/
def HasQuotDim (S T : V → Prop) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ (∀ x, S x ↔ ∃ y, T y ∧ Span l (x + y)) ∧
    ∀ m b l', l = m ++ b :: l' → ¬∃ y, T y ∧ Span l' (b + y)

/-- A spanning list as short as the dimension has no redundant entry. -/
theorem not_span_of_length {l : List V} {d : Nat} (h : HasDim (Span l) d) (hl : l.length = d)
    {m l' : List V} {b : V} (he : l = m ++ b :: l') : ¬Span l' b := fun hb => by
  obtain ⟨c, hcd, hc, hcs⟩ := h
  have := indep_length_le (cs := m ++ l') hc fun x hx => span_mono (fun y hy => by
    rw [he] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact span_of_mem (List.mem_append_left _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact span_append_right _ hb
      · exact span_of_mem (List.mem_append_right _ hy)) x ((hcs x).mpr (span_of_mem hx))
  rw [hcd, ← hl, he, List.length_append, List.length_append, List.length_cons] at this
  exact Nat.not_succ_le_self _ this

/-- Dimensions subtract in a quotient. -/
theorem quotDim_of_dims {S T : V → Prop} {s t : Nat} (hS : HasDim S s) (hT : HasDim T t)
    (h : ∀ x, T x → S x) : ∃ k, k + t = s ∧ HasQuotDim S T k := by
  obtain ⟨m, hmd, hm, hms⟩ := id hS
  obtain ⟨l, hld, hl, hls⟩ := hT
  obtain ⟨ds, hlen, hs⟩ := steinitz m l hl fun x hx =>
    (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))
  have hdim : HasDim (Span (ds ++ l)) s := hS.congr fun x => (hms x).trans (hs x)
  have hlen' : (ds ++ l).length = s := by rw [List.length_append, ← hlen, hmd]
  refine ⟨ds.length, by rw [← hld, ← hlen, hmd], ds, rfl, fun x => ?_, ?_⟩
  · rw [hms x, hs x, span_append]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, (hls y).mpr hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, (hls y).mp hy, h⟩⟩
  · rintro n b l' he ⟨y, hy, hb⟩
    refine not_span_of_length hdim hlen' (m := n) (l' := l' ++ l) (b := b) ?_
      (span_append.mpr ⟨y, (hls y).mp hy, hb⟩)
    rw [he, List.append_assoc, List.cons_append]

/-! ### Linear images -/

theorem span_map {f : V → W} (hf : IsAdd f) : ∀ {l : List V} {y : W},
    Span (l.map f) y ↔ ∃ x, Span l x ∧ f x = y
  | [], y => ⟨fun h => ⟨0, rfl, by rw [hf.map_zero]; exact h.symm⟩, fun ⟨x, hx, h⟩ => by
      rw [← h, show x = 0 from hx, hf.map_zero]; rfl⟩
  | b :: l, y => by
    constructor
    · rintro (h | h)
      · obtain ⟨x, hx, h⟩ := (span_map hf).mp h
        exact ⟨x, Or.inl hx, h⟩
      · obtain ⟨x, hx, h⟩ := (span_map hf).mp h
        exact ⟨x + b, Or.inr (by rwa [add_self_right]), by rw [hf.map_add, h, add_self_right]⟩
    · rintro ⟨x, hx | hx, h⟩
      · exact Or.inl ((span_map hf).mpr ⟨x, hx, h⟩)
      · exact Or.inr ((span_map hf).mpr ⟨x + b, hx, by rw [hf.map_add, h]⟩)

/-- An injective linear map preserves dimension. -/
theorem HasDim.map {S : V → Prop} {d : Nat} (h : HasDim S d) {f : V → W} (hf : IsAdd f)
    (hi : ∀ x, S x → f x = 0 → x = 0) : HasDim (fun y => ∃ x, S x ∧ f x = y) d := by
  obtain ⟨l, hl, hin, hs⟩ := h
  refine ⟨l.map f, by rw [List.length_map, hl], ?_, fun y => ?_⟩
  · have key : ∀ m : List V, Indep m → (∀ x, Span m x → S x) → Indep (m.map f) := by
      intro m
      induction m with
      | nil => exact fun _ _ => trivial
      | cons b m ih =>
        refine fun hm hmS => ⟨fun hb => ?_, ih hm.2 fun x hx => hmS x (Or.inl hx)⟩
        obtain ⟨x, hx, he⟩ := (span_map hf).mp hb
        have h0 := hi (x + b) (hmS _ (span_add (Or.inl hx) (span_head b m)))
          (by rw [hf.map_add, he, add_self])
        exact hm.1 (eq_of_add_eq_zero h0 ▸ hx)
    exact key l hin fun x hx => (hs x).mpr hx
  · rw [span_map hf]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (hs x).mp hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, (hs x).mpr hx, h⟩⟩

/-- Transport along a pair of inverse linear maps between two subspaces. -/
theorem HasDim.equiv {S : V → Prop} {T : W → Prop} {d : Nat} (h : HasDim S d) {f : V → W}
    {g : W → V} (hf : IsAdd f) (hg : IsAdd g) (hST : ∀ x, S x → T (f x) ∧ g (f x) = x)
    (hTS : ∀ y, T y → S (g y) ∧ f (g y) = y) : HasDim T d :=
  (h.map hf fun x hx h0 => by rw [← (hST x hx).2, h0, hg.map_zero]).congr fun y =>
    ⟨fun ⟨x, hx, he⟩ => he ▸ (hST x hx).1, fun hy => ⟨g y, hTS y hy⟩⟩

omit [Char2 V] in
theorem hasDim_zero : HasDim (fun x : V => x = 0) 0 := ⟨[], rfl, trivial, fun _ => Iff.rfl⟩

/-- Dimensions add in a direct product. -/
theorem HasDim.prod {S : V → Prop} {T : W → Prop} {a b : Nat} (hS : HasDim S a)
    (hT : HasDim T b) : HasDim (fun x : V × W => S x.1 ∧ T x.2) (a + b) := by
  obtain ⟨l, hl, hli, hls⟩ := hS
  obtain ⟨m, hm, hmi, hms⟩ := hT
  have h2 : HasDim (fun x : V × W => x.1 = 0 ∧ T x.2) b := by
    refine HasDim.equiv ⟨m, hm, hmi, hms⟩ (f := fun y => ((0 : V), y)) (g := Prod.snd)
      ⟨fun x y => Prod.ext (zero_add 0).symm rfl, rfl⟩ ⟨fun _ _ => rfl, rfl⟩
      (fun x hx => ⟨⟨rfl, hx⟩, rfl⟩) (fun y hy => ⟨hy.2, Prod.ext hy.1.symm rfl⟩)
  obtain ⟨m', hm', hmi', hms'⟩ := h2
  have key : ∀ l : List V, Indep l →
      Indep (l.map (fun v => (v, (0 : W))) ++ m') ∧
      ∀ x : V × W, (Span l x.1 ∧ T x.2) ↔ Span (l.map (fun v => (v, (0 : W))) ++ m') x := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨hmi', hms'⟩
    | cons c l ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih hi.2
      refine ⟨⟨fun hc => hi.1 ((h2 _).mpr hc).1, h1⟩, fun x => ?_⟩
      refine Iff.trans ?_ (or_congr (h2 x) (h2 (x + (c, 0))))
      show (Span l x.1 ∨ Span l (x.1 + c)) ∧ T x.2 ↔
        (Span l x.1 ∧ T x.2) ∨ (Span l (x.1 + c) ∧ T (x + (c, (0 : W))).2)
      have e : (x + (c, (0 : W))).2 = x.2 := add_zero x.2
      rw [e]
      exact ⟨fun ⟨h, ht⟩ => h.elim (fun h => Or.inl ⟨h, ht⟩) fun h => Or.inr ⟨h, ht⟩,
        fun h => h.elim (fun h => ⟨Or.inl h.1, h.2⟩) fun h => ⟨Or.inr h.1, h.2⟩⟩
  refine ⟨l.map (fun v => (v, (0 : W))) ++ m', by
    rw [List.length_append, List.length_map, hl, hm'], (key l hli).1, fun x => ?_⟩
  exact Iff.trans (and_congr (hls x.1) Iff.rfl) ((key l hli).2 x)

/-! ### Rank and nullity of a list of vectors -/

/-- Membership in a span, decided by trying every combination. -/
def inSpan [DecidableEq V] : List V → V → Bool
  | [], x => decide (x = 0)
  | b :: l, x => inSpan l x || inSpan l (x + b)

omit [Char2 V] in
theorem inSpan_iff [DecidableEq V] : ∀ {l : List V} {x : V}, inSpan l x = true ↔ Span l x
  | [], _ => decide_eq_true_iff
  | b :: l, x => by
    show (inSpan l x || inSpan l (x + b)) = true ↔ _
    rw [Bool.or_eq_true, inSpan_iff, inSpan_iff]; rfl

omit [Char2 V] in
theorem span_dec [DecidableEq V] (l : List V) (x : V) : Span l x ∨ ¬Span l x := by
  cases h : inSpan l x with
  | true => exact Or.inl (inSpan_iff.mp h)
  | false => exact Or.inr fun hs => by rw [inSpan_iff.mpr hs] at h; exact nomatch h

/-- The number of vectors in the list that are not combinations of the later ones. -/
def listRank [DecidableEq V] : List V → Nat
  | [] => 0
  | b :: l => if inSpan l b then listRank l else listRank l + 1

theorem listRank_spec [DecidableEq V] : ∀ l : List V, HasDim (Span l) (listRank l)
  | [] => hasDim_zero
  | b :: l => by
    obtain ⟨m, hm, hi, hs⟩ := listRank_spec l
    rcases span_dec l b with h | h
    · have e : listRank (b :: l) = listRank l := by
        simp only [listRank, inSpan_iff.mpr h, ↓reduceIte]
      rw [e]
      refine HasDim.congr ⟨m, hm, hi, hs⟩ fun x => ⟨Or.inl, fun hx => ?_⟩
      exact span_mono (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h) span_of_mem) x hx
    · have e : listRank (b :: l) = listRank l + 1 := by
        simp only [listRank, ↓reduceIte, Bool.false_eq_true,
          Bool.eq_false_iff.mpr fun hb => h (inSpan_iff.mp hb)]
      rw [e]
      exact ⟨b :: m, by rw [List.length_cons, hm], ⟨fun hb => h ((hs b).mpr hb), hi⟩,
        fun x => or_congr (hs x) (hs (x + b))⟩

/-- Rank and nullity for a linear map restricted to a span. -/
theorem rank_nullity_list [DecidableEq W] {f : V → W} (hf : IsAdd f) : ∀ l : List V, Indep l →
    ∃ k r, k + r = l.length ∧ HasDim (fun x => Span l x ∧ f x = 0) k ∧
      HasDim (Span (l.map f)) r
  | [], _ => ⟨0, 0, rfl, hasDim_zero.congr fun x => ⟨fun h => ⟨h, by rw [h, hf.map_zero]⟩,
      fun h => h.1⟩, hasDim_zero⟩
  | b :: l, hi => by
    obtain ⟨k, r, hkr, ⟨ks, hk, hki, hks⟩, ⟨rs, hr, hri, hrs⟩⟩ := rank_nullity_list hf l hi.2
    rcases span_dec (l.map f) (f b) with h | h
    · obtain ⟨s, hs, hsb⟩ := (span_map hf).mp h
      refine ⟨k + 1, r, by rw [Nat.add_right_comm, hkr]; rfl,
        ⟨(b + s) :: ks, by rw [List.length_cons, hk], ⟨fun hb => ?_, hki⟩, fun x => ?_⟩, ?_⟩
      · have := span_add ((hks _).mpr hb).1 hs
        rw [add_self_right] at this
        exact hi.1 this
      · have e0 : f (b + s) = 0 := by rw [hf.map_add, hsb, add_self]
        constructor
        · rintro ⟨hx | hx, h0⟩
          · exact Or.inl ((hks x).mp ⟨hx, h0⟩)
          · refine Or.inr ((hks _).mp ⟨?_, by rw [hf.map_add, h0, e0, add_zero]⟩)
            rw [← add_assoc]; exact span_add hx hs
        · rintro (hx | hx)
          · exact ⟨Or.inl ((hks x).mpr hx).1, ((hks x).mpr hx).2⟩
          · have h1 := (hks _).mpr hx
            refine ⟨Or.inr ?_, ?_⟩
            · have := span_add h1.1 hs
              rwa [← add_assoc, add_self_right] at this
            · have := h1.2
              rwa [hf.map_add, e0, add_zero] at this
      · refine HasDim.congr ⟨rs, hr, hri, hrs⟩ fun x => ⟨Or.inl, fun hx => ?_⟩
        exact span_mono (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h) span_of_mem) x hx
    · refine ⟨k, r + 1, by rw [← Nat.add_assoc, hkr]; rfl,
        HasDim.congr ⟨ks, hk, hki, hks⟩ fun x => ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩, ?_⟩,
        ⟨f b :: rs, by rw [List.length_cons, hr], ⟨fun hb => h ((hrs _).mpr hb), hri⟩,
          fun x => or_congr (hrs x) (hrs (x + f b))⟩⟩
      rintro ⟨hx | hx, h0⟩
      · exact ⟨hx, h0⟩
      · refine absurd ((span_map hf).mpr ⟨x + b, hx, ?_⟩) h
        rw [hf.map_add, h0, zero_add]

end Span

/-! ## Binary matrices -/

section Rank
variable {ι κ : Type}

instance [FinType ι] {V : Type} [DecidableEq V] : DecidableEq (ι → V) := fun f g =>
  if h : (FinType.elems : List ι).all (fun i => decide (f i = g i)) = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (FinType.complete i)))
  else isFalse fun e => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun e i))

variable [FinType ι] [FinType κ]

/-- The list of columns. -/
def columns (M : Matrix ι κ Bool) : List (ι → Bool) :=
  (FinType.elems : List κ).map fun j i => M i j

/-- The rank of a binary matrix: the number of columns outside the span of the later columns. -/
def rank (M : Matrix ι κ Bool) : Nat := listRank (columns M)

/-- The kernel of a binary matrix. -/
def Ker (M : Matrix ι κ Bool) (x : κ → Bool) : Prop := mulVec M x = 0

/-- The image of a binary matrix. -/
def Im (M : Matrix ι κ Bool) (y : ι → Bool) : Prop := ∃ x, mulVec M x = y

theorem span_listMap {V : Type} [AddMon V] [Char2 V] (s : Bool → V → V)
    (s0 : ∀ v, s false v = 0) (s1 : ∀ v, s true v = v) (f : κ → V) :
    ∀ {l : List κ}, l.Nodup → ∀ y, Span (l.map f) y ↔ ∃ c : κ → Bool,
      listSum (fun j => s (c j) (f j)) l = y
  | [], _, y => ⟨fun h => ⟨fun _ => false, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | j :: l, hn, y => by
    have hn := List.nodup_cons.mp hn
    have key : ∀ (b : Bool) (c : κ → Bool),
        listSum (fun i => s ((fun i => if i = j then b else c i) i) (f i)) (j :: l) =
          s b (f j) + listSum (fun i => s (c i) (f i)) l := by
      intro b c
      rw [listSum]
      refine congr (congrArg _ (by simp only [↓reduceIte])) (listSum_congr fun x hx => ?_)
      have : x ≠ j := fun e => hn.1 (e ▸ hx)
      simp only [eq_false this, ↓reduceIte]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc⟩ := (span_listMap s s0 s1 f hn.2 y).mp h
        exact ⟨_, (key false c).trans (by rw [s0, zero_add, hc])⟩
      · obtain ⟨c, hc⟩ := (span_listMap s s0 s1 f hn.2 _).mp h
        exact ⟨_, (key true c).trans (by rw [s1, hc, add_comm, add_self_right])⟩
    · rintro ⟨c, hc⟩
      rw [listSum] at hc
      cases hcj : c j with
      | false =>
        rw [hcj, s0, zero_add] at hc
        exact Or.inl ((span_listMap s s0 s1 f hn.2 y).mpr ⟨c, hc⟩)
      | true =>
        rw [hcj, s1] at hc
        refine Or.inr ((span_listMap s s0 s1 f hn.2 _).mpr ⟨c, ?_⟩)
        rw [← hc, add_comm (f j), add_self_right]

omit [FinType ι] in
/-- The span of the columns is the image. -/
theorem span_columns (M : Matrix ι κ Bool) (y : ι → Bool) : Span (columns M) y ↔ Im M y := by
  refine (span_listMap (fun b v i => v i * b) (fun v => funext fun i => mul_zero _)
    (fun v => funext fun i => mul_one _) (fun j i => M i j) FinType.nodup y).trans ?_
  have e : ∀ c : κ → Bool, listSum (fun j i => M i j * c j) (FinType.elems : List κ) = mulVec M c :=
    fun c => funext fun i => sum_apply (fun j i => M i j * c j) i
  exact ⟨fun ⟨c, h⟩ => ⟨c, (e c).symm.trans h⟩, fun ⟨c, h⟩ => ⟨c, (e c).trans h⟩⟩

/-- The rank is the dimension of the image. -/
theorem rank_spec (M : Matrix ι κ Bool) : HasDim (Im M) (rank M) :=
  (listRank_spec (columns M)).congr (span_columns M)

theorem rank_eq_of_im {M : Matrix ι κ Bool} {d : Nat} (h : HasDim (Im M) d) : rank M = d :=
  (rank_spec M).unique h

/-! ### The whole space -/

/-- The unit vector at `j`. -/
def unit (j : κ) : κ → Bool := fun i => delta i j

omit [FinType ι] in
theorem mulVec_unit (M : Matrix ι κ Bool) (j : κ) : mulVec M (unit j) = fun i => M i j :=
  funext fun i => sum_mul_delta j (M i)

theorem indep_units : ∀ {l : List κ}, l.Nodup → Indep (l.map unit)
  | [], _ => trivial
  | j :: l, h => by
    have h := List.nodup_cons.mp h
    refine ⟨fun hs => ?_, indep_units h.2⟩
    have : (unit j : κ → Bool) j = 0 := by
      refine span_least (S := fun x : κ → Bool => x j = 0) rfl
        (fun x y hx hy => by rw [pi_add, hx, hy, zero_add]) (fun x hx => ?_) _ hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact delta_ne fun e => h.1 (e ▸ hi)
    rw [unit, delta_self] at this
    exact nomatch this

/-- The space of all binary vectors has the expected dimension. -/
theorem hasDim_univ : HasDim (fun _ : κ → Bool => True) (card κ) := by
  refine ⟨(FinType.elems : List κ).map unit, List.length_map _, indep_units FinType.nodup,
    fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩
  have h := (span_columns (fun i j : κ => (delta i j : Bool)) x).mpr
    ⟨x, funext fun i => sum_delta_mul i x⟩
  exact h

/-- Rank and nullity. -/
theorem rank_nullity (M : Matrix ι κ Bool) : ∃ k, HasDim (Ker M) k ∧ k + rank M = card κ := by
  obtain ⟨l, hl, hi, hs⟩ := hasDim_univ (κ := κ)
  obtain ⟨k, r, hkr, hk, hr⟩ := rank_nullity_list (mulVec_isAdd M) l hi
  refine ⟨k, hk.congr fun x => ⟨fun h => h.2, fun h => ⟨(hs x).mp trivial, h⟩⟩, ?_⟩
  rw [rank_eq_of_im (hr.congr fun y => ?_), hkr, hl]
  rw [span_map (mulVec_isAdd M)]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, (hs x).mp trivial, h⟩⟩

theorem rank_add_of_ker {M : Matrix ι κ Bool} {k : Nat} (h : HasDim (Ker M) k) :
    k + rank M = card κ := by
  obtain ⟨k', hk', e⟩ := rank_nullity M
  rwa [h.unique hk']

theorem ker_of_rank (M : Matrix ι κ Bool) {k : Nat} (h : k + rank M = card κ) :
    HasDim (Ker M) k := by
  obtain ⟨k', hk', e⟩ := rank_nullity M
  rwa [Nat.add_right_cancel (h.trans e.symm)]

/-! ### Row rank equals column rank -/

omit [FinType κ] in
/-- If every column lies in the span of `l`, some list of the same length spans every row. -/
theorem rows_of_columns : ∀ (l : List (ι → Bool)) (M : Matrix ι κ Bool),
    (∀ j, Span l fun i => M i j) →
    ∃ m : List (κ → Bool), m.length = l.length ∧ ∀ i, Span m (M i)
  | [], M, h => ⟨[], rfl, fun i => funext fun j => congrFun (h j) i⟩
  | c :: l, M, h => by
    let t : κ → Bool := fun j => !inSpan l fun i => M i j
    obtain ⟨m, hm, hs⟩ := rows_of_columns l (fun i j => M i j + t j * c i) fun j => by
      cases ht : inSpan l fun i => M i j with
      | true =>
        have e : (fun i => M i j + t j * c i) = fun i => M i j := funext fun i => by
          show _ + (!_) * _ = _
          rw [ht]; exact (congrArg _ (zero_mul _)).trans (add_zero _)
        rw [e]; exact inSpan_iff.mp ht
      | false =>
        have e : (fun i => M i j + t j * c i) = (fun i => M i j) + c := funext fun i => by
          show _ + (!_) * _ = _
          rw [ht]; exact congrArg _ (one_mul _)
        rw [e]
        refine (h j).resolve_left fun hs => ?_
        rw [inSpan_iff.mpr hs] at ht; exact nomatch ht
    refine ⟨t :: m, by rw [List.length_cons, List.length_cons, hm], fun i => ?_⟩
    cases hc : c i with
    | false =>
      refine Or.inl ?_
      have e : (fun j => M i j + t j * c i) = M i := funext fun j => by
        rw [hc]; exact (congrArg _ (mul_zero _)).trans (add_zero _)
      rw [← e]; exact hs i
    | true =>
      refine Or.inr ?_
      have e : (fun j => M i j + t j * c i) = M i + t := funext fun j => by
        rw [hc]; exact congrArg _ (mul_one _)
      rw [← e]; exact hs i

theorem rank_transpose_le (M : Matrix ι κ Bool) : rank (transpose M) ≤ rank M := by
  obtain ⟨l, hl, _, hs⟩ := rank_spec M
  obtain ⟨m, hm, hms⟩ := rows_of_columns l M fun j => (hs _).mp ⟨unit j, mulVec_unit M j⟩
  obtain ⟨l', hl', hi', hs'⟩ := rank_spec (transpose M)
  rw [← hl', ← hl, ← hm]
  refine indep_length_le hi' fun x hx => ?_
  have h := (span_columns (transpose M) x).mpr ((hs' x).mpr (span_of_mem hx))
  refine span_mono (fun y hy => ?_) x h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact hms i

/-- Row rank equals column rank. -/
theorem rank_transpose (M : Matrix ι κ Bool) : rank (transpose M) = rank M :=
  Nat.le_antisymm (rank_transpose_le M) (rank_transpose_le (transpose M))

end Rank

end QldpcKunneth



/-!
# Polynomials over the field with two elements

A nonzero polynomial has leading coefficient one, so it is a binary numeral read from the constant
term upwards. This gives every polynomial exactly one representation, and arithmetic evaluates in
the kernel.
-/

namespace QldpcKunneth

/-- A nonzero polynomial: `one` is `1`, `b0 p` is `t p` and `b1 p` is `1 + t p`. -/
inductive Pos : Type
  | one : Pos
  | b0 : Pos → Pos
  | b1 : Pos → Pos
  deriving DecidableEq

/-- A polynomial in `t` with coefficients in the field with two elements. -/
inductive Poly : Type
  | zero : Poly
  | pos : Pos → Poly
  deriving DecidableEq

namespace Poly

instance : Zero Poly := ⟨zero⟩
instance : One Poly := ⟨pos Pos.one⟩

/-- `cons b p` is `b + t p`. -/
def cons : Bool → Poly → Poly
  | false, zero => zero
  | true, zero => pos Pos.one
  | false, pos p => pos (Pos.b0 p)
  | true, pos p => pos (Pos.b1 p)

/-- The number of coefficients up to the leading one. It is zero for the zero polynomial. -/
def size : Poly → Nat
  | zero => 0
  | pos p => go p
where
  /-- The size of a nonzero polynomial. -/
  go : Pos → Nat
  | Pos.one => 1
  | Pos.b0 p => go p + 1
  | Pos.b1 p => go p + 1

/-- The degree. The zero polynomial is given degree zero. -/
def deg (p : Poly) : Nat := p.size - 1

/-- The coefficient of `t ^ n`. -/
def coeff : Poly → Nat → Bool
  | zero, _ => false
  | pos p, n => go p n
where
  /-- The coefficients of a nonzero polynomial. -/
  go : Pos → Nat → Bool
  | Pos.one, 0 => true
  | Pos.one, _ + 1 => false
  | Pos.b0 _, 0 => false
  | Pos.b0 p, n + 1 => go p n
  | Pos.b1 _, 0 => true
  | Pos.b1 p, n + 1 => go p n

/-- Induction on the constant term. -/
theorem cons_induction {P : Poly → Prop} (h0 : P 0) (h : ∀ b p, P p → P (cons b p)) : ∀ p, P p
  | zero => h0
  | pos p => go p
where
  /-- The nonzero case. -/
  go : ∀ p, P (pos p)
  | Pos.one => h true zero h0
  | Pos.b0 p => h false (pos p) (go p)
  | Pos.b1 p => h true (pos p) (go p)

theorem coeff_zero (n : Nat) : coeff 0 n = false := rfl

theorem coeff_cons_zero : ∀ (b : Bool) (p : Poly), coeff (cons b p) 0 = b
  | false, zero => rfl
  | true, zero => rfl
  | false, pos _ => rfl
  | true, pos _ => rfl

theorem coeff_cons_succ : ∀ (b : Bool) (p : Poly) (n : Nat), coeff (cons b p) (n + 1) = coeff p n
  | false, zero, _ => rfl
  | true, zero, _ => rfl
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

/-- Two polynomials with the same coefficients are equal. -/
theorem ext {p q : Poly} (h : ∀ n, coeff p n = coeff q n) : p = q := by
  have exists_true : ∀ p : Pos, ∃ n, coeff (pos p) n = true := by
    intro p
    induction p with
    | one => exact ⟨0, rfl⟩
    | b0 p ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, h⟩
    | b1 p _ => exact ⟨0, rfl⟩
  have key : ∀ p q : Pos, (∀ n, coeff (pos p) n = coeff (pos q) n) → p = q := by
    intro p
    induction p with
    | one =>
      intro q h
      cases q with
      | one => rfl
      | b0 q => exact nomatch h 0
      | b1 q =>
        obtain ⟨n, hn⟩ := exists_true q
        exact nomatch (h (n + 1)).trans hn
    | b0 p ih =>
      intro q h
      cases q with
      | one => exact nomatch h 0
      | b0 q => rw [ih q fun n => h (n + 1)]
      | b1 q => exact nomatch h 0
    | b1 p ih =>
      intro q h
      cases q with
      | one =>
        obtain ⟨n, hn⟩ := exists_true p
        exact nomatch (h (n + 1)).symm.trans hn
      | b0 q => exact nomatch h 0
      | b1 q => rw [ih q fun n => h (n + 1)]
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | pos q => obtain ⟨n, hn⟩ := exists_true q; exact nomatch (h n).trans hn
  | pos p =>
    cases q with
    | zero => obtain ⟨n, hn⟩ := exists_true p; exact nomatch (h n).symm.trans hn
    | pos q => rw [key p q h]

/-! ## Addition -/

/-- The sum of two nonzero polynomials. -/
def addPos : Pos → Pos → Poly
  | Pos.one, Pos.one => zero
  | Pos.one, Pos.b0 q => pos (Pos.b1 q)
  | Pos.one, Pos.b1 q => pos (Pos.b0 q)
  | Pos.b0 p, Pos.one => pos (Pos.b1 p)
  | Pos.b0 p, Pos.b0 q => cons false (addPos p q)
  | Pos.b0 p, Pos.b1 q => cons true (addPos p q)
  | Pos.b1 p, Pos.one => pos (Pos.b0 p)
  | Pos.b1 p, Pos.b0 q => cons true (addPos p q)
  | Pos.b1 p, Pos.b1 q => cons false (addPos p q)

/-- The sum of two polynomials. -/
protected def add : Poly → Poly → Poly
  | zero, q => q
  | p, zero => p
  | pos p, pos q => addPos p q

instance : Add Poly := ⟨Poly.add⟩

theorem coeff_add : ∀ (p q : Poly) (n : Nat), coeff (p + q) n = coeff p n + coeff q n
  | zero, q, n => (QldpcKunneth.zero_add (coeff q n)).symm
  | pos p, zero, n => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | pos p, pos q, n => go p q n
where
  /-- The case of two nonzero polynomials. -/
  go : ∀ (p q : Pos) (n : Nat), coeff (addPos p q) n = coeff (pos p) n + coeff (pos q) n
  | Pos.one, Pos.one, 0 => rfl
  | Pos.one, Pos.one, _ + 1 => rfl
  | Pos.one, Pos.b0 _, 0 => rfl
  | Pos.one, Pos.b0 q, n + 1 => (QldpcKunneth.zero_add (coeff (pos q) n)).symm
  | Pos.one, Pos.b1 _, 0 => rfl
  | Pos.one, Pos.b1 q, n + 1 => (QldpcKunneth.zero_add (coeff (pos q) n)).symm
  | Pos.b0 _, Pos.one, 0 => rfl
  | Pos.b0 p, Pos.one, n + 1 => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | Pos.b1 _, Pos.one, 0 => rfl
  | Pos.b1 p, Pos.one, n + 1 => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | Pos.b0 _, Pos.b0 _, 0 => coeff_cons_zero _ _
  | Pos.b0 p, Pos.b0 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b0 _, Pos.b1 _, 0 => coeff_cons_zero _ _
  | Pos.b0 p, Pos.b1 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b1 _, Pos.b0 _, 0 => coeff_cons_zero _ _
  | Pos.b1 p, Pos.b0 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b1 _, Pos.b1 _, 0 => coeff_cons_zero _ _
  | Pos.b1 p, Pos.b1 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)

instance : AddMon Poly where
  add_assoc a b c := ext fun n => by simp only [coeff_add, QldpcKunneth.add_assoc]
  add_comm a b := ext fun n => by simp only [coeff_add, QldpcKunneth.add_comm]
  zero_add _ := rfl

instance : Char2 Poly := ⟨fun a => ext fun n => by rw [coeff_add, Char2.add_self]; rfl⟩

theorem cons_add (a b : Bool) (p q : Poly) : cons a p + cons b q = cons (a + b) (p + q) :=
  ext fun n => by
    rw [coeff_add]
    cases n with
    | zero => rw [coeff_cons_zero, coeff_cons_zero, coeff_cons_zero]
    | succ n => rw [coeff_cons_succ, coeff_cons_succ, coeff_cons_succ, coeff_add]

theorem cons_false_zero : cons false 0 = 0 := rfl

theorem cons_split (b : Bool) (p : Poly) : cons b p = cons b 0 + cons false p := by
  rw [cons_add, QldpcKunneth.zero_add]
  cases b <;> rfl

/-! ## Multiplication -/

/-- Multiplication by a constant. -/
def smul : Bool → Poly → Poly
  | false, _ => 0
  | true, p => p

theorem smul_add (b : Bool) (p q : Poly) : smul b (p + q) = smul b p + smul b q := by
  cases b
  · exact (QldpcKunneth.zero_add 0).symm
  · rfl

theorem add_smul (a b : Bool) (p : Poly) : smul (a + b) p = smul a p + smul b p := by
  cases a
  · cases b <;> rfl
  · cases b
    · exact (QldpcKunneth.add_zero _).symm
    · exact (Char2.add_self _).symm

theorem smul_zero (b : Bool) : smul b 0 = 0 := by cases b <;> rfl

/-- The product of a nonzero polynomial and a polynomial. -/
def mulPos : Pos → Poly → Poly
  | Pos.one, q => q
  | Pos.b0 p, q => cons false (mulPos p q)
  | Pos.b1 p, q => q + cons false (mulPos p q)

/-- The product of two polynomials. -/
protected def mul : Poly → Poly → Poly
  | zero, _ => zero
  | pos p, q => mulPos p q

instance : Mul Poly := ⟨Poly.mul⟩

theorem zero_mul' (q : Poly) : (0 : Poly) * q = 0 := rfl

theorem cons_mul : ∀ (b : Bool) (p q : Poly), cons b p * q = smul b q + cons false (p * q)
  | false, zero, _ => rfl
  | true, zero, q => (QldpcKunneth.add_zero q).symm
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

theorem mul_zero' (p : Poly) : p * 0 = 0 := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih => rw [cons_mul, ih, smul_zero]; rfl

theorem mul_add' (p q r : Poly) : p * (q + r) = p * q + p * r := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih =>
    have e : cons false (p * q + p * r) = cons false (p * q) + cons false (p * r) := by
      rw [cons_add]; rfl
    rw [cons_mul, cons_mul, cons_mul, ih, smul_add, e, add_swap]

theorem mul_cons (p : Poly) (b : Bool) (q : Poly) :
    p * cons b q = smul b p + cons false (p * q) := by
  induction p using cons_induction with
  | h0 => rw [smul_zero]; rfl
  | h a p ih =>
    have e1 : smul a (cons b q) = cons (a && b) 0 + cons false (smul a q) := by
      cases a
      · rfl
      · exact cons_split b q
    have e2 : smul b (cons a p) = cons (a && b) 0 + cons false (smul b p) := by
      cases b
      · cases a <;> rfl
      · cases a
        · rfl
        · exact cons_split true p
    have e3 : ∀ x y : Poly, cons false (x + y) = cons false x + cons false y := fun x y => by
      rw [cons_add]; rfl
    rw [cons_mul, cons_mul, ih, e1, e2, e3, e3, QldpcKunneth.add_assoc, QldpcKunneth.add_assoc,
      QldpcKunneth.add_left_comm (cons false (smul a q))]

theorem mul_comm' (p q : Poly) : p * q = q * p := by
  induction p using cons_induction with
  | h0 => rw [mul_zero']; rfl
  | h b p ih => rw [cons_mul, mul_cons, ih]

theorem add_mul' (p q r : Poly) : (p + q) * r = p * r + q * r := by
  rw [mul_comm', mul_add', mul_comm' r p, mul_comm' r q]

theorem smul_mul (b : Bool) (p q : Poly) : smul b p * q = smul b (p * q) := by cases b <;> rfl

theorem shift_mul (p q : Poly) : cons false p * q = cons false (p * q) := by
  rw [cons_mul]; rfl

theorem mul_assoc' (p q r : Poly) : p * q * r = p * (q * r) := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih => rw [cons_mul, cons_mul, add_mul', smul_mul, shift_mul, ih]

/-- Polynomials form a commutative ring. The involution on them is the identity. -/
instance : StarCommRing Poly where
  neg := id
  add_neg := Char2.add_self
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  one_mul _ := rfl
  mul_add := mul_add'
  star := id
  star_star _ := rfl
  star_add _ _ := rfl
  star_mul _ _ := rfl

/-! ## Size and degree -/

theorem size_cons : ∀ (b : Bool) (p : Poly), cons b p ≠ 0 → size (cons b p) = size p + 1
  | false, zero, h => absurd rfl h
  | true, zero, _ => rfl
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

theorem size_cons_le (b : Bool) (p : Poly) : size (cons b p) ≤ size p + 1 := by
  by_cases h : cons b p = 0
  · rw [h]; exact Nat.zero_le _
  · rw [size_cons b p h]; exact Nat.le_refl _

theorem size_eq_zero : ∀ {p : Poly}, size p = 0 → p = 0
  | zero, _ => rfl
  | pos Pos.one, h => nomatch h
  | pos (Pos.b0 _), h => nomatch h
  | pos (Pos.b1 _), h => nomatch h

theorem cons_eq_zero {b : Bool} {p : Poly} (h : cons b p = 0) : b = false ∧ p = 0 :=
  match b, p, h with
  | false, zero, _ => ⟨rfl, rfl⟩

theorem size_pos {p : Poly} (h : p ≠ 0) : 0 < size p :=
  Nat.pos_of_ne_zero fun h0 => h (size_eq_zero h0)

theorem size_eq_deg_add_one {p : Poly} (h : p ≠ 0) : size p = deg p + 1 :=
  (Nat.succ_pred_eq_of_pos (size_pos h)).symm

/-- The size bounds the support, and it is the least such bound. -/
theorem size_le_iff (p : Poly) : ∀ n, size p ≤ n ↔ ∀ m, n ≤ m → coeff p m = false := by
  induction p using cons_induction with
  | h0 => exact fun n => ⟨fun _ _ _ => rfl, fun _ => Nat.zero_le _⟩
  | h b p ih =>
    intro n
    by_cases h0 : cons b p = 0
    · rw [h0]; exact ⟨fun _ _ _ => rfl, fun _ => Nat.zero_le _⟩
    · rw [size_cons b p h0]
      cases n with
      | zero =>
        refine ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun h => absurd (ext fun m => ?_) h0⟩
        exact h m (Nat.zero_le m)
      | succ n =>
        rw [Nat.succ_le_succ_iff, ih n]
        constructor
        · intro h m hm
          cases m with
          | zero => exact absurd hm (Nat.not_succ_le_zero _)
          | succ m => rw [coeff_cons_succ]; exact h m (Nat.le_of_succ_le_succ hm)
        · intro h m hm
          rw [← coeff_cons_succ b p m]; exact h (m + 1) (Nat.succ_le_succ hm)

theorem coeff_of_size_le {p : Poly} {n : Nat} (h : size p ≤ n) : coeff p n = false :=
  (size_le_iff p n).mp h n (Nat.le_refl n)

theorem size_add_le {p q : Poly} {n : Nat} (hp : size p ≤ n) (hq : size q ≤ n) :
    size (p + q) ≤ n := (size_le_iff _ n).mpr fun m hm => by
  rw [coeff_add, (size_le_iff p n).mp hp m hm, (size_le_iff q n).mp hq m hm]; rfl

/-- The leading coefficient is one. -/
theorem coeff_deg (p : Poly) : p ≠ 0 → coeff p (deg p) = true := by
  intro h
  cases hc : coeff p (deg p) with
  | true => rfl
  | false =>
    have hs := size_eq_deg_add_one h
    have : size p ≤ deg p := (size_le_iff p _).mpr fun m hm => by
      rcases Nat.eq_or_lt_of_le hm with e | hlt
      · rw [← e, hc]
      · exact (size_le_iff p (size p)).mp (Nat.le_refl _) m (by rw [hs]; exact hlt)
    rw [hs] at this
    exact absurd this (Nat.not_succ_le_self _)

/-- Polynomials of the same size have a smaller sum. -/
theorem size_add_lt {p q : Poly} {n : Nat} (hp : size p = n + 1) (hq : size q = n + 1) :
    size (p + q) ≤ n := by
  have lead : ∀ {r : Poly}, size r = n + 1 → coeff r n = true := fun {r} hr => by
    have h0 : r ≠ 0 := fun e => by rw [e] at hr; exact nomatch hr
    have hd : deg r = n := by rw [deg, hr]; rfl
    rw [← hd]; exact coeff_deg r h0
  refine (size_le_iff _ n).mpr fun m hm => ?_
  rw [coeff_add]
  rcases Nat.eq_or_lt_of_le hm with e | hlt
  · rw [← e, lead hp, lead hq]; rfl
  · rw [(size_le_iff p _).mp (Nat.le_of_eq hp) m hlt, (size_le_iff q _).mp (Nat.le_of_eq hq) m hlt]
    rfl

theorem size_add_eq {p q : Poly} (h : size q < size p) : size (p + q) = size p := by
  refine Nat.le_antisymm (size_add_le (Nat.le_refl _) (Nat.le_of_lt h)) ?_
  refine Nat.le_of_not_lt fun hlt => ?_
  cases hp : size p with
  | zero => rw [hp] at h; exact Nat.not_lt_zero _ h
  | succ n =>
    rw [hp] at h hlt
    have := size_add_le (Nat.le_of_lt_succ hlt) (Nat.le_of_lt_succ h)
    rw [add_self_right, hp] at this
    exact Nat.not_succ_le_self _ this

theorem size_mul_aux (q : Poly) (hq : q ≠ 0) : ∀ p : Pos,
    pos p * q ≠ 0 ∧ size (pos p * q) + 1 = size (pos p) + size q
  | Pos.one => ⟨hq, Nat.add_comm _ _⟩
  | Pos.b0 p => by
    obtain ⟨h0, h⟩ := size_mul_aux q hq p
    have e : pos (Pos.b0 p) * q = cons false (pos p * q) := cons_mul false (pos p) q
    have hn : cons false (pos p * q) ≠ 0 := fun h => h0 (cons_eq_zero h).2
    rw [e]
    refine ⟨hn, ?_⟩
    rw [size_cons _ _ hn, h]
    exact (Nat.add_right_comm (size (pos p)) 1 (size q)).symm
  | Pos.b1 p => by
    obtain ⟨h0, h⟩ := size_mul_aux q hq p
    have e : pos (Pos.b1 p) * q = cons false (pos p * q) + q :=
      (cons_mul true (pos p) q).trans (QldpcKunneth.add_comm _ _)
    have hn : cons false (pos p * q) ≠ 0 := fun h => h0 (cons_eq_zero h).2
    have hlt : size q < size (cons false (pos p * q)) := by
      rw [size_cons _ _ hn, h, Nat.add_comm]
      exact Nat.lt_add_of_pos_right (size_pos (p := pos p) fun e => nomatch e)
    have hs : size (cons false (pos p * q) + q) = size (pos p * q) + 1 := by
      rw [size_add_eq hlt, size_cons _ _ hn]
    rw [e]
    refine ⟨fun e0 => ?_, ?_⟩
    · rw [e0] at hs; exact nomatch hs
    · rw [hs, h]
      exact (Nat.add_right_comm (size (pos p)) 1 (size q)).symm

theorem mul_ne_zero {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  match p, hp with
  | zero, hp => absurd rfl hp
  | pos p, _ => (size_mul_aux q hq p).1

/-- Degrees add under multiplication. -/
theorem deg_mul {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p * q) = deg p + deg q := by
  have h : size (p * q) + 1 = size p + size q := match p, hp with
    | zero, hp => absurd rfl hp
    | pos p, _ => (size_mul_aux q hq p).2
  rw [size_eq_deg_add_one hp, size_eq_deg_add_one hq, size_eq_deg_add_one (mul_ne_zero hp hq),
    Nat.add_add_add_comm] at h
  exact Nat.add_right_cancel (m := 2) h

theorem mul_left_cancel {a b c : Poly} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  by_cases hbc : b + c = 0
  · exact eq_of_add_eq_zero hbc
  · refine absurd ?_ (mul_ne_zero ha hbc)
    rw [mul_add, h, Char2.add_self]

/-! ## Powers of the variable -/

/-- The monomial `t ^ n`. -/
def X : Nat → Poly
  | 0 => 1
  | n + 1 => cons false (X n)

theorem X_mul (n : Nat) (p : Poly) : X (n + 1) * p = cons false (X n * p) := shift_mul _ _

theorem X_add (m n : Nat) : X (m + n) = X m * X n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm, X, ih, X_mul]

theorem size_X : ∀ n, size (X n) = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [X, size_cons, size_X n]
    exact fun h => by have := size_X n; rw [(cons_eq_zero h).2] at this; exact nomatch this

theorem X_ne_zero (n : Nat) : X n ≠ 0 := fun h => by
  have := size_X n; rw [h] at this; exact nomatch this

theorem deg_X (n : Nat) : deg (X n) = n := by rw [deg, size_X]; rfl

theorem coeff_X : ∀ n m, coeff (X n) m = decide (n = m)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => coeff_cons_zero _ _
  | n + 1, m + 1 => by
    rw [X, coeff_cons_succ, coeff_X n m]
    exact decide_eq_decide.mpr Nat.succ_inj.symm

/-- The modulus `t ^ L - 1`, which is `t ^ L + 1` over this field. -/
def modulus (L : Nat) : Poly := X L + 1

theorem size_modulus {L : Nat} (hL : 0 < L) : size (modulus L) = L + 1 := by
  rw [modulus, size_add_eq, size_X]
  rw [size_X]; exact Nat.succ_lt_succ hL

theorem modulus_ne_zero {L : Nat} (hL : 0 < L) : modulus L ≠ 0 := fun h => by
  have := size_modulus hL; rw [h] at this; exact nomatch this

theorem deg_modulus {L : Nat} (hL : 0 < L) : deg (modulus L) = L := by
  rw [deg, size_modulus hL]; rfl

end Poly

end QldpcKunneth




/-!
# Division, greatest common divisors and ideals

Euclidean division, Bezout's identity and the dimension of the space of multiples of a polynomial
below a size bound.
-/

namespace QldpcKunneth

namespace Poly

/-! ## Division with remainder -/

/-- Quotient and remainder. Division by zero returns quotient zero. -/
def divMod (q : Poly) : Poly → Poly × Poly
  | zero => (0, 0)
  | pos p => go p
where
  /-- One step of long division, given the quotient and remainder of the higher terms. -/
  step (b : Bool) (r : Poly × Poly) : Poly × Poly :=
    let s := cons b r.2
    if size s < size q then (cons false r.1, s)
    else if q = 0 then (0, s) else (cons true r.1, s + q)
  /-- Long division of a nonzero polynomial. -/
  go : Pos → Poly × Poly
  | Pos.one => step true (0, 0)
  | Pos.b0 p => step false (go p)
  | Pos.b1 p => step true (go p)

/-- The quotient. -/
def quo (p q : Poly) : Poly := (divMod q p).1

/-- The remainder. -/
def rem (p q : Poly) : Poly := (divMod q p).2

theorem divMod_step {q : Poly} (hq : q ≠ 0) (b : Bool) {p : Poly} {r : Poly × Poly}
    (h : p = r.1 * q + r.2) (hs : size r.2 < size q) :
    cons b p = (divMod.step q b r).1 * q + (divMod.step q b r).2 ∧
      size (divMod.step q b r).2 < size q := by
  have e0 : cons b p = cons false (r.1 * q) + cons b r.2 := by
    rw [cons_add, ← h]
    cases b <;> rfl
  by_cases hlt : size (cons b r.2) < size q
  · have e : divMod.step q b r = (cons false r.1, cons b r.2) := by
      simp only [divMod.step, hlt, ↓reduceIte]
    rw [e]
    exact ⟨by rw [e0, shift_mul], hlt⟩
  · have e : divMod.step q b r = (cons true r.1, cons b r.2 + q) := by
      simp only [divMod.step, eq_false hlt, eq_false hq, ↓reduceIte]
    rw [e]
    refine ⟨?_, ?_⟩
    · show _ = cons true r.1 * q + (cons b r.2 + q)
      rw [e0, cons_mul]
      show _ = q + _ + _
      xor_ring
    · have hle : size (cons b r.2) = size q := Nat.le_antisymm
        (Nat.le_trans (size_cons_le b r.2) hs) (Nat.le_of_not_lt hlt)
      cases hn : size q with
      | zero => exact absurd (size_eq_zero hn) hq
      | succ n => exact Nat.lt_succ_of_le (size_add_lt (hle.trans hn) hn)

/-- Euclidean division. -/
theorem quo_rem (p : Poly) {q : Poly} (hq : q ≠ 0) :
    p = quo p q * q + rem p q ∧ size (rem p q) < size q :=
  match p with
  | zero => ⟨rfl, size_pos hq⟩
  | pos p => go p
where
  /-- The nonzero case. -/
  go : ∀ p : Pos, pos p = quo (pos p) q * q + rem (pos p) q ∧ size (rem (pos p) q) < size q
  | Pos.one => divMod_step hq true (p := 0) (r := (0, 0)) rfl (size_pos hq)
  | Pos.b0 p => divMod_step hq false (go p).1 (go p).2
  | Pos.b1 p => divMod_step hq true (go p).1 (go p).2

/-! ## Divisibility -/

instance : Dvd Poly := ⟨fun a b => ∃ c, b = a * c⟩

theorem dvd_refl (a : Poly) : a ∣ a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : Poly) : a ∣ 0 := ⟨0, (mul_zero a).symm⟩
theorem dvd_trans {a b c : Poly} (h : a ∣ b) (g : b ∣ c) : a ∣ c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x * y, mul_assoc _ _ _⟩
theorem dvd_add {a b c : Poly} (h : a ∣ b) (g : a ∣ c) : a ∣ b + c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x + y, (mul_add _ _ _).symm⟩
theorem dvd_mul_left {a b : Poly} (c : Poly) (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨c * x, mul_left_comm _ _ _⟩
theorem dvd_mul_right {a b : Poly} (c : Poly) (h : a ∣ b) : a ∣ b * c := by
  rw [mul_comm]; exact dvd_mul_left c h

theorem ne_zero_of_dvd {a b : Poly} (hb : b ≠ 0) (h : a ∣ b) : a ≠ 0 := fun ha => by
  obtain ⟨c, rfl⟩ := h
  exact hb (by rw [ha]; exact zero_mul c)

theorem deg_le_of_dvd {a b : Poly} (hb : b ≠ 0) (h : a ∣ b) : deg a ≤ deg b := by
  have ha := ne_zero_of_dvd hb h
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := fun hc => hb (by rw [hc, mul_zero])
  rw [deg_mul ha hc]; exact Nat.le_add_right _ _

theorem eq_zero_of_dvd_of_size_lt {a b : Poly} (h : a ∣ b) (hs : size b < size a) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · have h1 := deg_le_of_dvd hb h
    rw [size_eq_deg_add_one hb, size_eq_deg_add_one (ne_zero_of_dvd hb h)] at hs
    exact absurd (Nat.lt_of_succ_lt_succ hs) (Nat.not_lt_of_le h1)

theorem dvd_antisymm {a b : Poly} (h : a ∣ b) (g : b ∣ a) : a = b := by
  by_cases hb : b = 0
  · obtain ⟨c, rfl⟩ := g
    rw [hb]; exact zero_mul c
  · obtain ⟨c, hc⟩ := h
    have ha : a ≠ 0 := fun ha => hb (by rw [hc, ha]; exact zero_mul c)
    have hc0 : c ≠ 0 := fun h0 => hb (by rw [hc, h0, mul_zero])
    have hd := deg_le_of_dvd ha g
    rw [hc, deg_mul ha hc0] at hd
    have hd0 : deg c = 0 := Nat.le_antisymm
      (Nat.le_of_add_le_add_left (a := deg a) hd) (Nat.zero_le _)
    have : c = 1 := match c, hc0, hd0 with
      | zero, h, _ => absurd rfl h
      | pos Pos.one, _, _ => rfl
      | pos (Pos.b0 p), _, h => by
        have := size_pos (p := pos p) fun e => nomatch e
        exact absurd h (Nat.ne_of_gt this)
      | pos (Pos.b1 p), _, h => by
        have := size_pos (p := pos p) fun e => nomatch e
        exact absurd h (Nat.ne_of_gt this)
    rw [hc, this, mul_one]

theorem rem_eq_zero_iff {p q : Poly} (hq : q ≠ 0) : rem p q = 0 ↔ q ∣ p := by
  obtain ⟨h, hs⟩ := quo_rem p hq
  constructor
  · intro h0
    rw [h0, add_zero] at h
    exact ⟨quo p q, h.trans (mul_comm _ _)⟩
  · intro hd
    refine eq_zero_of_dvd_of_size_lt ?_ hs
    have h2 := dvd_add hd (dvd_mul_left (quo p q) (dvd_refl q))
    have e : p + quo p q * q = rem p q := by
      have := congrArg (· + quo p q * q) h
      refine this.trans ?_
      show quo p q * q + rem p q + quo p q * q = _
      rw [add_comm (quo p q * q), add_self_right]
    rwa [e] at h2

/-- The remainder is the only representative of its class of small size. -/
theorem rem_unique {p q r : Poly} (hq : q ≠ 0) (hd : q ∣ p + r) (hr : size r < size q) :
    rem p q = r := by
  obtain ⟨h, hs⟩ := quo_rem p hq
  cases hn : size q with
  | zero => exact absurd (size_eq_zero hn) hq
  | succ n =>
    refine eq_of_add_eq_zero (eq_zero_of_dvd_of_size_lt (a := q) ?_ ?_)
    · have h2 := dvd_add hd (dvd_mul_left (quo p q) (dvd_refl q))
      have e : p + r + quo p q * q = rem p q + r := by
        have h3 : p + quo p q * q = rem p q := by
          refine (congrArg (· + quo p q * q) h).trans ?_
          show quo p q * q + rem p q + quo p q * q = _
          rw [add_comm (quo p q * q), add_self_right]
        rw [← h3]; xor_ring
      rwa [e] at h2
    · rw [hn] at hs hr ⊢
      exact Nat.lt_succ_of_le (size_add_le (Nat.le_of_lt_succ hs) (Nat.le_of_lt_succ hr))

/-! ## Greatest common divisors -/

/-- Euclid's algorithm with a step bound. -/
def gcdAux : Nat → Poly → Poly → Poly
  | 0, p, _ => p
  | n + 1, p, q => if q = 0 then p else gcdAux n q (rem p q)

/-- The greatest common divisor. -/
def gcd (p q : Poly) : Poly := gcdAux (size q) p q

theorem gcdAux_spec : ∀ (n : Nat) (p q : Poly), size q ≤ n →
    (gcdAux n p q ∣ p ∧ gcdAux n p q ∣ q) ∧ ∃ x y, gcdAux n p q = x * p + y * q
  | 0, p, q, h => by
    have hq : q = 0 := size_eq_zero (Nat.le_antisymm h (Nat.zero_le _))
    rw [hq]
    exact ⟨⟨dvd_refl p, dvd_zero p⟩, 1, 0, by rw [mul_zero, add_zero]; rfl⟩
  | n + 1, p, q, h => by
    by_cases hq : q = 0
    · have e : gcdAux (n + 1) p q = p := by simp only [gcdAux, hq, ↓reduceIte]
      rw [e, hq]
      exact ⟨⟨dvd_refl p, dvd_zero p⟩, 1, 0, by rw [mul_zero, add_zero]; rfl⟩
    · have e : gcdAux (n + 1) p q = gcdAux n q (rem p q) := by
        simp only [gcdAux, eq_false hq, ↓reduceIte]
      obtain ⟨hdiv, hs⟩ := quo_rem p hq
      obtain ⟨⟨h1, h2⟩, x, y, hxy⟩ :=
        gcdAux_spec n q (rem p q) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hs h))
      rw [e]
      refine ⟨⟨?_, h1⟩, y, x + y * quo p q, ?_⟩
      · have := dvd_add (dvd_mul_left (quo p q) h1) h2
        rwa [← hdiv] at this
      · have hr : rem p q = p + quo p q * q := by
          refine Eq.symm ((congrArg (· + quo p q * q) hdiv).trans ?_)
          show quo p q * q + rem p q + quo p q * q = _
          rw [add_comm (quo p q * q), add_self_right]
        rw [hxy]
        conv => lhs; rw [hr]
        rw [mul_add, add_mul, mul_assoc]
        xor_ring

theorem gcd_dvd_left (p q : Poly) : gcd p q ∣ p := (gcdAux_spec _ p q (Nat.le_refl _)).1.1
theorem gcd_dvd_right (p q : Poly) : gcd p q ∣ q := (gcdAux_spec _ p q (Nat.le_refl _)).1.2

/-- Bezout's identity. -/
theorem bezout (p q : Poly) : ∃ x y, gcd p q = x * p + y * q :=
  (gcdAux_spec _ p q (Nat.le_refl _)).2

theorem dvd_gcd {d p q : Poly} (hp : d ∣ p) (hq : d ∣ q) : d ∣ gcd p q := by
  obtain ⟨x, y, h⟩ := bezout p q
  rw [h]; exact dvd_add (dvd_mul_left x hp) (dvd_mul_left y hq)

theorem dvd_gcd_iff {d p q : Poly} : d ∣ gcd p q ↔ d ∣ p ∧ d ∣ q :=
  ⟨fun h => ⟨dvd_trans h (gcd_dvd_left p q), dvd_trans h (gcd_dvd_right p q)⟩,
    fun h => dvd_gcd h.1 h.2⟩

/-- The greatest common divisor is determined by the common divisors. -/
theorem gcd_eq_of {g p q : Poly} (h : ∀ d, d ∣ g ↔ d ∣ p ∧ d ∣ q) : gcd p q = g :=
  dvd_antisymm ((h _).mpr ⟨gcd_dvd_left p q, gcd_dvd_right p q⟩)
    (dvd_gcd_iff.mpr ((h g).mp (dvd_refl g)))

theorem gcd_comm (p q : Poly) : gcd p q = gcd q p :=
  gcd_eq_of fun _ => dvd_gcd_iff.trans And.comm

theorem gcd_assoc (p q r : Poly) : gcd (gcd p q) r = gcd p (gcd q r) :=
  gcd_eq_of fun _ => by rw [dvd_gcd_iff, dvd_gcd_iff, dvd_gcd_iff, and_assoc]

theorem gcd_eq_left {p q : Poly} (h : p ∣ q) : gcd p q = p :=
  gcd_eq_of fun _ => ⟨fun h' => ⟨h', dvd_trans h' h⟩, And.left⟩

/-! ## Dimension of an ideal below a size bound -/

/-- Multiples of `d` of size at most `deg d + e` form a space of dimension `e`. -/
theorem hasDim_multiples {d : Poly} (hd : d ≠ 0) : ∀ e : Nat,
    HasDim (fun p : Poly => d ∣ p ∧ size p ≤ deg d + e) e
  | 0 => hasDim_zero.congr fun p => by
    constructor
    · rintro rfl; exact ⟨dvd_zero d, Nat.zero_le _⟩
    · rintro ⟨h, hs⟩
      refine eq_zero_of_dvd_of_size_lt h ?_
      rw [size_eq_deg_add_one hd]; exact Nat.lt_succ_of_le hs
  | e + 1 => by
    obtain ⟨l, hl, hi, hs⟩ := hasDim_multiples hd e
    have hb : size (X e * d) = deg d + e + 1 := by
      rw [size_eq_deg_add_one (mul_ne_zero (X_ne_zero e) hd), deg_mul (X_ne_zero e) hd, deg_X,
        Nat.add_comm e]
    have hdb : d ∣ X e * d := dvd_mul_left _ (dvd_refl d)
    refine ⟨X e * d :: l, by rw [List.length_cons, hl], ⟨fun h => ?_, hi⟩, fun p => ⟨?_, ?_⟩⟩
    · have := ((hs _).mpr h).2
      rw [hb] at this
      exact Nat.not_succ_le_self _ this
    · rintro ⟨h, hp⟩
      rcases Nat.eq_or_lt_of_le hp with he | hlt
      · exact Or.inr ((hs _).mp ⟨dvd_add h hdb, size_add_lt he hb⟩)
      · exact Or.inl ((hs _).mp ⟨h, Nat.le_of_lt_succ hlt⟩)
    · rintro (h | h)
      · have := (hs _).mpr h
        exact ⟨this.1, Nat.le_succ_of_le this.2⟩
      · have := (hs _).mpr h
        have h1 := dvd_add this.1 hdb
        have h2 := size_add_le (Nat.le_succ_of_le this.2) (Nat.le_of_eq hb)
        rw [add_self_right] at h1 h2
        exact ⟨h1, h2⟩

end Poly

end QldpcKunneth



/-!
# The ring of binary polynomials modulo `t ^ L - 1`

An element is its list of `L` coefficients, and multiplication is cyclic convolution. The map
`ofPoly` from polynomials is a surjective ring homomorphism whose kernel is the set of multiples of
`t ^ L - 1`. Circulant matrices are the matrices of multiplication, and transposing one applies
the involution that sends `t` to its inverse.
-/

namespace QldpcKunneth

/-! ## Subtraction of indices modulo `L` -/

section Index
variable {L : Nat}

theorem sub_rel (i j : Fin L) : (i - j).val + j.val = i.val ∨ (i - j).val + j.val = i.val + L := by
  have hv : (i - j).val = (L - j.val + i.val) % L := rfl
  have hj : L - j.val + j.val = L := Nat.sub_add_cancel (Nat.le_of_lt j.isLt)
  by_cases h : j.val ≤ i.val
  · obtain ⟨d, hd⟩ := Nat.le.dest h
    have e : L - j.val + i.val = d + L := by
      rw [← hd, ← Nat.add_assoc, hj, Nat.add_comm]
    have hlt : d < L := Nat.lt_of_le_of_lt (by rw [← hd]; exact Nat.le_add_left _ _) i.isLt
    rw [hv, e, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    exact Or.inl (by rw [← hd, Nat.add_comm])
  · have hlt : L - j.val + i.val < L := by
      have := Nat.add_lt_add_left (Nat.lt_of_not_le h) (L - j.val)
      rwa [hj] at this
    rw [hv, Nat.mod_eq_of_lt hlt]
    exact Or.inr (by rw [Nat.add_right_comm, hj, Nat.add_comm])

theorem no_wrap {a b : Nat} (h : a < L) : a ≠ b + L := fun e =>
  Nat.not_lt_of_le (Nat.le_add_left L b) (e ▸ h)

theorem sub_unique {i j k : Fin L} (h : k.val + j.val = i.val ∨ k.val + j.val = i.val + L) :
    k = i - j := by
  refine Fin.ext (Nat.add_right_cancel (m := j.val) ?_)
  rcases h with h | h <;> rcases sub_rel i j with g | g
  · rw [h, g]
  · refine absurd (Nat.add_right_cancel (m := j.val) ?_) (no_wrap (b := k.val) (i - j).isLt)
    rw [g, ← h, Nat.add_right_comm]
  · refine absurd (Nat.add_right_cancel (m := j.val) ?_) (no_wrap (b := (i - j).val) k.isLt)
    rw [h, ← g, Nat.add_right_comm]
  · rw [h, g]

/-- The index before `i`, cyclically. -/
def prev : {L : Nat} → Fin L → Fin L
  | _ + 1, ⟨0, _⟩ => Fin.last _
  | _ + 1, ⟨i + 1, h⟩ => ⟨i, Nat.lt_of_succ_lt h⟩

theorem prev_rel : ∀ {L : Nat} (i : Fin L),
    (prev i).val + 1 = i.val ∨ (prev i).val + 1 = i.val + L
  | n + 1, ⟨0, _⟩ => Or.inr (Nat.zero_add (n + 1)).symm
  | _ + 1, ⟨_ + 1, _⟩ => Or.inl rfl

theorem prev_sub (i j : Fin L) : prev (i - j) = prev i - j := by
  refine sub_unique ?_
  have hk := (prev (i - j)).isLt
  have hp := (prev i).isLt
  have hj := j.isLt
  have key : ∀ {a b : Nat}, (prev (i - j)).val + 1 + j.val = a → (prev i).val + 1 = b → a = b →
      (prev (i - j)).val + j.val = (prev i).val := fun h1 h2 h3 => by
    refine Nat.add_right_cancel (m := 1) ?_
    rw [Nat.add_right_comm, h1, h2, h3]
  rcases prev_rel (i - j) with h1 | h1 <;> rcases sub_rel i j with h2 | h2 <;>
    rcases prev_rel i with h3 | h3
  · exact Or.inl (key (by rw [h1, h2]) h3 rfl)
  · exfalso
    have e : (prev i).val + 1 = (prev (i - j)).val + 1 + j.val + L := by rw [h1, h2, h3]
    have : (prev i).val = (prev (i - j)).val + j.val + L :=
      Nat.add_right_cancel (m := 1) (by rw [e, Nat.add_right_comm _ 1 j.val, Nat.add_right_comm _ 1 L])
    exact no_wrap hp this
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, h2, ← h3, Nat.add_right_comm]
  · exact Or.inl (key (by rw [h1, h2]) h3 rfl)
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, ← h3, Nat.add_right_comm]
  · refine Or.inl (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, h3]
  · exfalso
    have e : (prev (i - j)).val + 1 + j.val = (prev i).val + 1 + L + L := by
      rw [h1, Nat.add_right_comm, h2, h3]
    have h4 : (prev (i - j)).val + 1 + j.val < L + L := Nat.add_lt_add_of_le_of_lt hk hj
    rw [e, Nat.add_assoc] at h4
    exact Nat.not_lt_of_le (Nat.le_add_left (L + L) _) h4
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, Nat.add_right_comm _ L 1, h3]

theorem sub_val_eq_zero {i j : Fin L} : (i - j).val = 0 ↔ i = j := by
  constructor
  · intro h
    rcases sub_rel i j with g | g <;> rw [h, Nat.zero_add] at g
    · exact Fin.ext g.symm
    · exact absurd g (no_wrap j.isLt)
  · rintro rfl
    have := sub_unique (i := i) (j := i) (k := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
      (Or.inl (Nat.zero_add _))
    rw [← this]

/-- The index opposite to `i`, cyclically. -/
def opp (i : Fin L) : Fin L := i - i - i

theorem opp_rel (i : Fin L) : (opp i).val + i.val = 0 ∨ (opp i).val + i.val = L := by
  have h := sub_rel (i - i) i
  rw [sub_val_eq_zero.mpr rfl, Nat.zero_add] at h
  exact h

theorem opp_unique {i k : Fin L} (h : k.val + i.val = 0 ∨ k.val + i.val = L) : k = opp i :=
  sub_unique (by rw [sub_val_eq_zero.mpr rfl, Nat.zero_add]; exact h)

theorem opp_opp (i : Fin L) : opp (opp i) = i :=
  (opp_unique (by rw [Nat.add_comm]; exact opp_rel i)).symm

theorem opp_sub (i j : Fin L) : opp (i - j) = j - i := by
  refine sub_unique ?_
  have hi := i.isLt
  have e : ∀ {a b : Nat}, (opp (i - j)).val + (i - j).val = a → (i - j).val + j.val = b →
      (opp (i - j)).val + b = a + j.val := fun h1 h2 => by rw [← h1, ← h2, Nat.add_assoc]
  rcases opp_rel (i - j) with h1 | h1 <;> rcases sub_rel i j with h2 | h2
  · exact Or.inl (by rw [e h1 h2, Nat.zero_add])
  · have := e h1 h2
    rw [Nat.zero_add, ← Nat.add_assoc] at this
    exact absurd this.symm (no_wrap j.isLt)
  · exact Or.inr (by rw [e h1 h2, Nat.add_comm])
  · have := e h1 h2
    rw [← Nat.add_assoc, Nat.add_comm L] at this
    exact Or.inl (Nat.add_right_cancel this)

end Index

/-! ## The ring -/

/-- The ring of binary polynomials modulo `t ^ L - 1`, as coefficient vectors. -/
abbrev Cyc (L : Nat) : Type := Fin L → Bool

namespace Cyc
open Poly
variable {L : Nat}

/-- The circulant matrix with first column `x`. -/
def circulant (x : Cyc L) : Matrix (Fin L) (Fin L) Bool := fun i j => x (i - j)

/-- Cyclic convolution. -/
instance : Mul (Cyc L) := ⟨fun x y => mulVec (circulant x) y⟩

theorem mul_def (x y : Cyc L) : x * y = mulVec (circulant x) y := rfl

instance : One (Cyc L) := ⟨fun i => decide (i.val = 0)⟩

/-- The polynomial with the given coefficients. -/
def build : (n : Nat) → (Fin n → Bool) → Poly
  | 0, _ => 0
  | n + 1, f => cons (f 0) (build n fun i => f i.succ)

/-- The representative of degree below `L`. -/
def toPoly (x : Cyc L) : Poly := build L x

theorem size_build : ∀ (n : Nat) (f : Fin n → Bool), size (build n f) ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, _ => Nat.le_trans (size_cons_le _ _) (Nat.succ_le_succ (size_build n _))

theorem coeff_build : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), coeff (build n f) i.val = f i
  | _ + 1, _, ⟨0, _⟩ => coeff_cons_zero _ _
  | n + 1, _, ⟨i + 1, h⟩ => (coeff_cons_succ _ _ _).trans
      (coeff_build n _ ⟨i, Nat.lt_of_succ_lt_succ h⟩)

theorem size_toPoly (x : Cyc L) : size (toPoly x) ≤ L := size_build L x
theorem coeff_toPoly (x : Cyc L) (i : Fin L) : coeff (toPoly x) i.val = x i := coeff_build L x i

/-- The class of a polynomial: its remainder modulo `t ^ L - 1`. -/
def ofPoly (L : Nat) (p : Poly) : Cyc L := fun i => coeff (rem p (modulus L)) i.val

/-- Two polynomials below the size bound agree when their first `L` coefficients agree. -/
theorem ext_of_size {p q : Poly} (hp : size p ≤ L) (hq : size q ≤ L)
    (h : ∀ i : Fin L, coeff p i.val = coeff q i.val) : p = q := Poly.ext fun n => by
  by_cases hn : n < L
  · exact h ⟨n, hn⟩
  · rw [(size_le_iff p L).mp hp n (Nat.le_of_not_lt hn),
      (size_le_iff q L).mp hq n (Nat.le_of_not_lt hn)]

theorem toPoly_isAdd : IsAdd (toPoly (L := L)) := IsAdd.of_add fun x y =>
  ext_of_size (size_toPoly _) (size_add_le (size_toPoly x) (size_toPoly y)) fun i => by
    rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly]; rfl

section Positive
variable (hL : 0 < L)
include hL

theorem toPoly_ofPoly (p : Poly) : toPoly (ofPoly L p) = rem p (modulus L) := by
  have hs := (quo_rem p (modulus_ne_zero hL)).2
  rw [size_modulus hL] at hs
  exact ext_of_size (size_toPoly _) (Nat.le_of_lt_succ hs) fun i => coeff_toPoly _ i

theorem dvd_toPoly_ofPoly (p : Poly) : modulus L ∣ p + toPoly (ofPoly L p) := by
  obtain ⟨h, _⟩ := quo_rem p (modulus_ne_zero hL)
  rw [toPoly_ofPoly hL]
  refine ⟨quo p (modulus L), ?_⟩
  refine (congrArg (· + rem p (modulus L)) h).trans ?_
  show quo p _ * _ + rem p _ + rem p _ = _
  rw [add_self_right, mul_comm]

theorem ofPoly_eq {p : Poly} {x : Cyc L} (h : modulus L ∣ p + toPoly x) : ofPoly L p = x :=
  funext fun i => by
    show coeff (rem p (modulus L)) i.val = x i
    rw [rem_unique (modulus_ne_zero hL) h, coeff_toPoly]
    rw [size_modulus hL]; exact Nat.lt_succ_of_le (size_toPoly x)

theorem ofPoly_toPoly (x : Cyc L) : ofPoly L (toPoly x) = x :=
  ofPoly_eq hL (by rw [add_self]; exact dvd_zero _)

/-- The kernel of `ofPoly` consists of the multiples of `t ^ L - 1`. -/
theorem ofPoly_eq_iff {p q : Poly} : ofPoly L p = ofPoly L q ↔ modulus L ∣ p + q := by
  have hq := dvd_toPoly_ofPoly hL q
  constructor
  · intro h
    have hp := dvd_toPoly_ofPoly hL p
    rw [h] at hp
    have := dvd_add hp hq
    rwa [add_swap, add_self, add_zero] at this
  · intro h
    refine ofPoly_eq hL ?_
    have := dvd_add h hq
    rwa [add_assoc, add_self_left] at this

theorem ofPoly_add (p q : Poly) : ofPoly L (p + q) = ofPoly L p + ofPoly L q := by
  refine ofPoly_eq hL ?_
  rw [toPoly_isAdd.map_add, add_swap]
  exact dvd_add (dvd_toPoly_ofPoly hL p) (dvd_toPoly_ofPoly hL q)

theorem ofPoly_isAdd : IsAdd (ofPoly L) := IsAdd.of_add (ofPoly_add hL)

omit hL in
theorem coeff_modulus (m : Nat) : coeff (modulus L) m = (decide (L = m) != decide (0 = m)) := by
  have h1 : (1 : Poly) = X 0 := rfl
  rw [modulus, coeff_add, h1, coeff_X, coeff_X]; rfl

/-- Multiplying by `t` moves every coefficient up by one place, cyclically. -/
theorem ofPoly_shift (p : Poly) : ofPoly L (cons false p) = fun i => ofPoly L p (prev i) := by
  have hX : ∀ q : Poly, cons false q = X 1 * q := fun q => (X_mul 0 q).symm
  refine ofPoly_eq hL ?_
  have h1 := dvd_mul_left (X 1) (dvd_toPoly_ofPoly hL p)
  rw [mul_add, ← hX, ← hX] at h1
  generalize ofPoly L p = v at h1
  suffices h2 : modulus L ∣ cons false (toPoly v) + toPoly (L := L) fun i => v (prev i) by
    have := dvd_add h1 h2
    rwa [add_assoc, add_self_left] at this
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos hL).symm⟩
  have hw := size_toPoly (L := n + 1) fun i => v (prev i)
  have hv := size_toPoly v
  have e : cons false (toPoly v) + toPoly (L := n + 1) (fun i => v (prev i)) =
      smul (v (Fin.last n)) (modulus (n + 1)) := Poly.ext fun m => by
    have hs : ∀ (b : Bool) (q : Poly) (m : Nat), coeff (smul b q) m = (b && coeff q m) :=
      fun b q m => by cases b <;> rfl
    rw [coeff_add, hs, coeff_modulus]
    cases m with
    | zero =>
      rw [coeff_cons_zero, coeff_toPoly (L := n + 1) _ ⟨0, hL⟩]
      show (false ^^ v (Fin.last n)) = (v (Fin.last n) && true)
      cases v (Fin.last n) <;> rfl
    | succ m =>
      rw [coeff_cons_succ]
      by_cases h : m + 1 < n + 1
      · rw [coeff_toPoly (L := n + 1) _ ⟨m + 1, h⟩, coeff_toPoly v ⟨m, Nat.lt_of_succ_lt h⟩]
        have e1 : decide (n + 1 = m + 1) = false := decide_eq_false (Nat.ne_of_gt h)
        rw [e1]
        show (v ⟨m, _⟩ ^^ v ⟨m, _⟩) = (_ && (false != false))
        cases v ⟨m, _⟩ <;> cases v (Fin.last n) <;> rfl
      · rw [(size_le_iff _ _).mp hw (m + 1) (Nat.le_of_not_lt h)]
        by_cases h2 : n = m
        · subst h2
          have e1 : decide (n + 1 = n + 1) = true := decide_eq_true rfl
          rw [e1, show coeff (toPoly v) n = v (Fin.last n) from coeff_toPoly v (Fin.last n)]
          show (v (Fin.last n) ^^ false) = (_ && true)
          cases v (Fin.last n) <;> rfl
        · have h3 : n + 1 ≤ m :=
            Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ (Nat.le_of_not_lt h)) h2
          rw [(size_le_iff _ _).mp hv m h3]
          have e1 : decide (n + 1 = m + 1) = false := decide_eq_false fun e => h2 (Nat.succ.inj e)
          rw [e1]
          show (false ^^ false) = (_ && (false != false))
          cases v (Fin.last n) <;> rfl
  rw [e]
  cases v (Fin.last n)
  · exact dvd_zero _
  · exact dvd_refl _

omit hL in
theorem one_mul_cyc (y : Cyc L) : 1 * y = y := funext fun i => by
  have e : circulant (1 : Cyc L) = delta := funext fun i => funext fun j => by
    show decide ((i - j).val = 0) = _
    by_cases h : i = j
    · rw [h, delta_self]; exact decide_eq_true (sub_val_eq_zero.mpr rfl)
    · rw [delta_ne h]; exact decide_eq_false fun h' => h (sub_val_eq_zero.mp h')
  rw [mul_def, e]
  exact sum_delta_mul i y

omit hL in
theorem shift_mul_cyc (x y : Cyc L) :
    (fun i => x (prev i) : Cyc L) * y = fun i => (x * y) (prev i) := funext fun i =>
  sum_congr fun j => by
    show x (prev (i - j)) * y j = x (prev i - j) * y j
    rw [prev_sub]

omit hL in
theorem add_mul_cyc (x y z : Cyc L) : (x + y) * z = x * z + y * z := funext fun i => by
  show sum (fun j => (x (i - j) + y (i - j)) * z j) = _
  simp only [QldpcKunneth.add_mul, sum_add]; rfl

omit hL in
theorem zero_mul_cyc (z : Cyc L) : 0 * z = 0 := funext fun i => by
  show sum (fun j => 0 * z j) = _
  simp only [QldpcKunneth.zero_mul, sum_zero]; rfl

theorem ofPoly_one : ofPoly L 1 = 1 := by
  refine ofPoly_eq hL ?_
  have e : toPoly (1 : Cyc L) = 1 := by
    refine ext_of_size (size_toPoly _) hL fun i => ?_
    rw [coeff_toPoly, show (1 : Poly) = X 0 from rfl, coeff_X]
    exact decide_eq_decide.mpr eq_comm
  rw [e, add_self]; exact dvd_zero _

/-- The map from polynomials preserves products. -/
theorem ofPoly_mul (p q : Poly) : ofPoly L (p * q) = ofPoly L p * ofPoly L q := by
  induction p using cons_induction with
  | h0 => rw [(ofPoly_isAdd hL).map_zero, zero_mul_cyc]; exact (ofPoly_isAdd hL).map_zero
  | h b p ih =>
    rw [cons_mul, ofPoly_add hL, ofPoly_shift hL, ih, cons_split b p, ofPoly_add hL,
      ofPoly_shift hL, add_mul_cyc, shift_mul_cyc]
    congr 1
    cases b
    · show ofPoly L 0 = ofPoly L 0 * _
      rw [(ofPoly_isAdd hL).map_zero, zero_mul_cyc]
    · show ofPoly L q = ofPoly L 1 * _
      rw [ofPoly_one hL, one_mul_cyc]

end Positive

/-! ### Ring laws and the involution -/

/-- The involution that sends `t` to its inverse. -/
def flip (x : Cyc L) : Cyc L := fun i => x (opp i)

theorem eq_of_zero (h : L = 0) (x y : Cyc L) : x = y := by
  subst h; exact funext fun i => i.elim0

theorem mul_comm_cyc (x y : Cyc L) : x * y = y * x := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact eq_of_zero hL _ _
  · rw [← ofPoly_toPoly hL x, ← ofPoly_toPoly hL y, ← ofPoly_mul hL, ← ofPoly_mul hL,
      QldpcKunneth.mul_comm]

theorem mul_assoc_cyc (x y z : Cyc L) : x * y * z = x * (y * z) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact eq_of_zero hL _ _
  · rw [← ofPoly_toPoly hL x, ← ofPoly_toPoly hL y, ← ofPoly_toPoly hL z, ← ofPoly_mul hL,
      ← ofPoly_mul hL, ← ofPoly_mul hL, ← ofPoly_mul hL, QldpcKunneth.mul_assoc]

/-- The transpose of a circulant matrix is the circulant matrix of the flipped element. -/
theorem circulant_transpose (x : Cyc L) : transpose (circulant x) = circulant (flip x) :=
  funext fun i => funext fun j => by
    show x (j - i) = x (opp (i - j))
    rw [opp_sub]

/-- The column of a circulant matrix is a product with a unit vector. -/
theorem circulant_col (x : Cyc L) (k : Fin L) : (fun i => circulant x i k) = x * (unit k : Cyc L) :=
  (mulVec_unit (circulant x) k).symm

/-- Circulant matrices multiply as ring elements do. -/
theorem circulant_mul (x y : Cyc L) : mulMat (circulant x) (circulant y) = circulant (x * y) :=
  funext fun i => funext fun k => by
    have h : (x * (y * (unit k : Cyc L))) i = (x * y * (unit k : Cyc L)) i := by rw [mul_assoc_cyc]
    rw [← circulant_col, ← circulant_col] at h
    exact h

theorem circulant_add (x y : Cyc L) (i j : Fin L) :
    circulant (x + y) i j = circulant x i j + circulant y i j := rfl

theorem circulant_injective {x y : Cyc L} (h : circulant x = circulant y) : x = y :=
  funext fun i => by
    have h0 : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have e : i = i - ⟨0, h0⟩ := sub_unique (Or.inl rfl)
    have := congrFun (congrFun h i) ⟨0, h0⟩
    rw [e]; exact this

theorem flip_flip (x : Cyc L) : flip (flip x) = x := funext fun i => congrArg x (opp_opp i)

theorem flip_mul (x y : Cyc L) : flip (x * y) = flip x * flip y := by
  refine circulant_injective ?_
  rw [mul_comm_cyc (flip x), ← circulant_mul, ← circulant_transpose, ← circulant_transpose,
    ← circulant_transpose, ← circulant_mul]
  exact funext fun i => funext fun j => sum_congr fun k => QldpcKunneth.mul_comm _ _

instance : StarCommRing (Cyc L) where
  neg := id
  add_neg := add_self
  mul_assoc := mul_assoc_cyc
  mul_comm := mul_comm_cyc
  one_mul := one_mul_cyc
  mul_add x y z := by
    rw [mul_comm_cyc, add_mul_cyc, mul_comm_cyc y, mul_comm_cyc z]
  star := flip
  star_star := flip_flip
  star_add _ _ := rfl
  star_mul := flip_mul

theorem star_def (x : Cyc L) (i : Fin L) : star x i = x (opp i) := rfl

theorem star_unit_mul_unit (k : Fin L) : star (unit k : Cyc L) * (unit k : Cyc L) = 1 := by
  rw [← circulant_col]
  refine funext fun i => ?_
  show delta (opp (i - k)) k = decide (i.val = 0)
  rw [opp_sub]
  by_cases h : i.val = 0
  · have e : k - i = k := (sub_unique (Or.inl (by rw [h]; rfl))).symm
    rw [e, delta_self]; exact (decide_eq_true h).symm
  · rw [delta_ne, decide_eq_false h]
    · rfl
    · intro e
      have hk := sub_rel k i
      rw [e] at hk
      rcases hk with hk | hk
      · exact h (Nat.add_left_cancel (n := k.val) hk)
      · exact absurd (Nat.add_left_cancel hk) (Nat.ne_of_lt i.isLt)

theorem ofPoly_X_one : ∀ {L : Nat}, 0 < L → ∃ k : Fin L, ofPoly L (X 1) = unit k
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, h => ⟨0, by
      rw [show X 1 = cons false 1 from rfl, ofPoly_shift h, ofPoly_one h]
      exact funext fun i => by revert i; decide⟩
  | n + 2, h => ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩, by
      rw [show X 1 = cons false 1 from rfl, ofPoly_shift h, ofPoly_one h]
      refine funext fun i => ?_
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨i + 2, hi⟩ =>
        show (0 : Bool) = delta _ _
        exact (delta_ne fun e =>
          Nat.succ_ne_zero i (Nat.succ.inj (congrArg Fin.val e))).symm⟩

/-- The involution inverts the class of every power of `t`. As a ring homomorphism it is
determined by this property. -/
theorem star_X_mul_X (hL : 0 < L) : ∀ n, star (ofPoly L (X n)) * ofPoly L (X n) = 1
  | 0 => by
    show star (ofPoly L 1) * ofPoly L 1 = 1
    rw [ofPoly_one hL, star_one, one_mul]
  | n + 1 => by
    obtain ⟨k, hk⟩ := ofPoly_X_one hL
    have e : star (ofPoly L (X 1)) * ofPoly L (X 1) = 1 := by rw [hk]; exact star_unit_mul_unit k
    rw [X_add, ofPoly_mul hL, star_mul, mul_assoc, mul_left_comm (star (ofPoly L (X 1))), e,
      mul_one, star_X_mul_X hL n]

end Cyc

end QldpcKunneth



/-!
# Lifted products

The lifted product of two matrices over a commutative ring with involution, its orthogonality, the
number of logical qubits of a binary CSS code, and the reduction of the lifted-product dimension to
two spaces of matrices killed on both sides.
-/

namespace QldpcKunneth

/-! ## The construction and its orthogonality -/

section Construction
variable {R ι κ ι' κ' : Type} [StarCommRing R] [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

/-- The X checks `[A ⊗ I | I ⊗ B]`. -/
def lpX (A : Matrix ι κ R) (B : Matrix ι' κ' R) : Matrix (ι × ι') (κ × ι' ⊕ ι × κ') R
  | p, .inl q => A p.1 q.1 * delta p.2 q.2
  | p, .inr q => delta p.1 q.1 * B p.2 q.2

/-- The Z checks `[I ⊗ B* | -A* ⊗ I]`, where the star is the conjugate transpose. -/
def lpZ (A : Matrix ι κ R) (B : Matrix ι' κ' R) : Matrix (κ × κ') (κ × ι' ⊕ ι × κ') R
  | p, .inl q => delta p.1 q.1 * adjoint B p.2 q.2
  | p, .inr q => -(adjoint A p.1 q.1 * delta p.2 q.2)

omit [FinType ι] [FinType κ'] in
theorem sum_left (f : κ × ι' → R) (g : κ → R) (k : ι')
    (h : ∀ j k', f (j, k') = delta k k' * g j) : sum f = sum g := by
  rw [sum_prod]
  refine sum_congr fun j => ?_
  rw [sum_congr (h j)]
  exact sum_delta_mul k fun _ => g j

omit [FinType κ] [FinType ι'] in
theorem sum_right (f : ι × κ' → R) (g : κ' → R) (i : ι)
    (h : ∀ i' l, f (i', l) = delta i i' * g l) : sum f = sum g := by
  rw [sum_prod]
  have e : ∀ i', sum (fun l => f (i', l)) = delta i i' * sum g := fun i' => by
    rw [sum_congr (h i'), mul_sum]
  rw [sum_congr e]
  exact sum_delta_mul i fun _ => sum g

/-- **Orthogonality of lifted products.** For every pair of matrices over a commutative ring with
involution, the X checks are orthogonal to the Z checks. -/
theorem lifted_product_orthogonal (A : Matrix ι κ R) (B : Matrix ι' κ' R) :
    mulMat (lpX A B) (adjoint (lpZ A B)) = 0 := funext fun p => funext fun q => by
  have h1 : sum (fun x : κ × ι' => lpX A B p (.inl x) * star (lpZ A B q (.inl x))) =
      A p.1 q.1 * B p.2 q.2 := by
    refine (sum_left _ (fun j => delta q.1 j * (A p.1 j * B p.2 q.2)) p.2 fun j k => ?_).trans
      (sum_delta_mul _ _)
    show A p.1 j * delta p.2 k * star (delta q.1 j * star (B k q.2)) = _
    rw [star_mul, star_star, star_delta]
    by_cases h : p.2 = k
    · rw [h, delta_self]; simp only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm]
    · rw [delta_ne h]; simp only [mul_zero, zero_mul]
  have h2 : sum (fun x : ι × κ' => lpX A B p (.inr x) * star (lpZ A B q (.inr x))) =
      -(A p.1 q.1 * B p.2 q.2) := by
    refine (sum_right _ (fun l => delta q.2 l * -(A p.1 q.1 * B p.2 l)) p.1 fun i l => ?_).trans
      (sum_delta_mul _ _)
    show delta p.1 i * B p.2 l * star (-(star (A i q.1) * delta q.2 l)) = _
    rw [star_neg, star_mul, star_star, star_delta, mul_neg, mul_neg, mul_neg]
    by_cases h : p.1 = i
    · rw [h, delta_self]; simp only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm]
    · rw [delta_ne h]; simp only [zero_mul]
  show sum (fun x => lpX A B p x * star (lpZ A B q x)) = 0
  rw [sum_sumType, h1, h2, add_neg]

/-! ## Matrices killed on both sides -/

/-- `Z` is killed by `A` acting on its first index and by `B` acting on its second index. -/
def JointKer (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Z : κ × κ' → R) : Prop :=
  (∀ j k, sum (fun l => B k l * Z (j, l)) = 0) ∧ ∀ i l, sum (fun j => A i j * Z (j, l)) = 0

theorem sumType_vec_eq_zero {α β V : Type} [AddMon V] {f : α ⊕ β → V} :
    f = 0 ↔ (∀ a, f (.inl a) = 0) ∧ ∀ b, f (.inr b) = 0 :=
  ⟨fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => funext fun x => match x with
      | .inl a => h.1 a
      | .inr b => h.2 b⟩

omit [FinType ι] [FinType ι'] in
theorem ker_adjoint_lpZ [Char2 R] (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Z : κ × κ' → R) :
    mulVec (adjoint (lpZ A B)) Z = 0 ↔ JointKer A B Z := by
  rw [sumType_vec_eq_zero]
  refine and_congr ⟨fun h j k => ?_, fun h x => ?_⟩ ⟨fun h i l => ?_, fun h x => ?_⟩
  all_goals
    first
    | (have e := h (j, k); refine Eq.trans ?_ e; symm)
    | (have e := h (i, l); refine Eq.trans ?_ e; symm)
    | (refine Eq.trans ?_ (h x.1 x.2))
  · refine sum_right _ _ j fun j' l => ?_
    show star (delta j' j * star (B k l)) * Z (j', l) = _
    rw [star_mul, star_star, star_delta, mul_assoc]
    by_cases hj : j = j'
    · rw [hj]
    · rw [delta_ne hj, delta_ne (Ne.symm hj), zero_mul, zero_mul]
  · refine sum_right _ _ x.1 fun j' l => ?_
    show star (delta j' x.1 * star (B x.2 l)) * Z (j', l) = _
    rw [star_mul, star_star, star_delta, mul_assoc]
    by_cases hj : x.1 = j'
    · rw [hj]
    · rw [delta_ne hj, delta_ne (Ne.symm hj), zero_mul, zero_mul]
  · refine sum_left _ _ l fun j l' => ?_
    show star (-(star (A i j) * delta l' l)) * Z (j, l') = _
    rw [star_neg, star_mul, star_star, star_delta, neg_eq]
    by_cases hl : l = l'
    · rw [hl, delta_self, one_mul, mul_one]
    · rw [delta_ne hl, delta_ne (Ne.symm hl), mul_zero, zero_mul, zero_mul]
  · refine sum_left _ _ x.2 fun j l' => ?_
    show star (-(star (A x.1 j) * delta l' x.2)) * Z (j, l') = _
    rw [star_neg, star_mul, star_star, star_delta, neg_eq]
    by_cases hl : x.2 = l'
    · rw [hl, delta_self, one_mul, mul_one]
    · rw [delta_ne hl, delta_ne (Ne.symm hl), mul_zero, zero_mul, zero_mul]

omit [FinType κ] [FinType κ'] in
theorem ker_adjoint_lpX (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Y : ι × ι' → R) :
    mulVec (adjoint (lpX A B)) Y = 0 ↔ JointKer (adjoint A) (adjoint B) Y := by
  rw [sumType_vec_eq_zero]
  have h1 : ∀ (j : κ) (k : ι'), sum (fun p => adjoint (lpX A B) (.inl (j, k)) p * Y p) =
      sum fun i => adjoint A j i * Y (i, k) := fun j k => sum_left _ _ k fun i k' => by
    show star (A i j * delta k' k) * Y (i, k') = _ * (star (A i j) * Y (i, k))
    rw [star_mul, star_delta]
    by_cases hk : k = k'
    · rw [hk, delta_self, one_mul, mul_one]
    · rw [delta_ne hk, delta_ne (Ne.symm hk), mul_zero, zero_mul, zero_mul]
  have h2 : ∀ (i : ι) (l : κ'), sum (fun p => adjoint (lpX A B) (.inr (i, l)) p * Y p) =
      sum fun k => adjoint B l k * Y (i, k) := fun i l => sum_right _ _ i fun i' k => by
    show star (delta i' i * B k l) * Y (i', k) = _ * (star (B k l) * Y (i, k))
    rw [star_mul, star_delta, mul_assoc]
    by_cases hi : i = i'
    · rw [hi]
    · rw [delta_ne hi, delta_ne (Ne.symm hi), zero_mul, zero_mul]
  exact ⟨fun h => ⟨fun i l => (h2 i l).symm.trans (h.2 (i, l)),
      fun j k => (h1 j k).symm.trans (h.1 (j, k))⟩,
    fun h => ⟨fun x => (h1 x.1 x.2).trans (h.2 x.1 x.2), fun x => (h2 x.1 x.2).trans (h.1 x.1 x.2)⟩⟩

end Construction

/-! ## Binary CSS codes -/

section CSS
variable {ρ σ ν : Type} [FinType ρ] [FinType σ] [FinType ν]

/-- The number of logical qubits: qubits minus the ranks of the two check matrices. -/
def logicalQubits (HX : Matrix ρ ν Bool) (HZ : Matrix σ ν Bool) : Nat :=
  card ν - rank HX - rank HZ

/-- For orthogonal checks the subtraction in `logicalQubits` never truncates, and the result is the
dimension of the logical space: cycles of `HX` modulo the row space of `HZ`. -/
theorem css_dimension {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) :
    logicalQubits HX HZ + rank HX + rank HZ = card ν ∧
      HasQuotDim (Ker HX) (Im (transpose HZ)) (logicalQubits HX HZ) := by
  obtain ⟨c, hc, hcr⟩ := rank_nullity HX
  have hz := rank_spec (transpose HZ)
  rw [rank_transpose] at hz
  obtain ⟨k, hk, hq⟩ := quotDim_of_dims hc hz fun x ⟨y, hy⟩ => by
    show mulVec HX x = 0
    rw [← hy, mulVec_mulVec, h]
    exact funext fun _ => (sum_congr fun _ => zero_mul _).trans sum_zero
  have e : k + rank HX + rank HZ = card ν := by rw [Nat.add_right_comm, hk, hcr]
  have hk' : logicalQubits HX HZ = k := by
    rw [logicalQubits, ← e, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hk']
  exact ⟨e, hq⟩

/-- The logical dimension from the dimensions of the relations among the checks. -/
theorem logicalQubits_of_relations {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) {x z : Nat} (hx : HasDim (Ker (transpose HX)) x)
    (hz : HasDim (Ker (transpose HZ)) z) :
    logicalQubits HX HZ + (card ρ + card σ) = card ν + (x + z) := by
  have h1 := rank_add_of_ker hx
  have h2 := rank_add_of_ker hz
  rw [rank_transpose] at h1 h2
  rw [← (css_dimension h).1, ← h1, ← h2]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- With as many checks as qubits, the logical dimension counts the relations among checks. -/
theorem logicalQubits_of_square {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) (hn : card ρ + card σ = card ν) {x z : Nat}
    (hx : HasDim (Ker (transpose HX)) x) (hz : HasDim (Ker (transpose HZ)) z) :
    logicalQubits HX HZ = x + z := by
  have := logicalQubits_of_relations h hx hz
  rw [hn, Nat.add_comm] at this
  exact Nat.add_left_cancel this

end CSS

/-! ## Binary expansion of a matrix over the cyclic ring -/

section Expand
variable {L : Nat} {ι κ μ : Type} [FinType κ]

/-- Replace every entry by its circulant matrix. -/
def expand (M : Matrix ι κ (Cyc L)) : Matrix (ι × Fin L) (κ × Fin L) Bool :=
  fun p q => (M p.1 q.1).circulant p.2 q.2

/-- Group a binary vector into blocks of length `L`. -/
def blocks (v : κ × Fin L → Bool) : κ → Cyc L := fun j r => v (j, r)

/-- Join blocks of length `L` into one binary vector. -/
def join (v : κ → Cyc L) : κ × Fin L → Bool := fun q => v q.1 q.2

omit [FinType κ] in
theorem blocks_isAdd : IsAdd (blocks (L := L) (κ := κ)) := ⟨fun _ _ => rfl, rfl⟩
omit [FinType κ] in
theorem join_isAdd : IsAdd (join (L := L) (κ := κ)) := ⟨fun _ _ => rfl, rfl⟩

theorem mulVec_expand (M : Matrix ι κ (Cyc L)) (v : κ × Fin L → Bool) :
    mulVec (expand M) v = join (mulVec M (blocks v)) := funext fun p => by
  show sum (fun q => expand M p q * v q) = sum (fun j => M p.1 j * blocks v j) p.2
  rw [sum_prod]
  exact (map_sum (h := fun x : Cyc L => x p.2) ⟨fun _ _ => rfl, rfl⟩ fun j => M p.1 j * blocks v j).symm

omit [FinType κ] in
theorem transpose_expand (M : Matrix ι κ (Cyc L)) : transpose (expand M) = expand (adjoint M) :=
  funext fun p => funext fun q =>
    congrFun (congrFun (Cyc.circulant_transpose (M q.1 p.1)) p.2) q.2

theorem mulMat_expand (M : Matrix ι κ (Cyc L)) (N : Matrix κ μ (Cyc L)) :
    mulMat (expand M) (expand N) = expand (mulMat M N) := funext fun p => funext fun q => by
  show sum (fun x => expand M p x * expand N x q) = _
  rw [sum_prod]
  refine Eq.trans (sum_congr fun j => ?_)
    (map_sum (h := fun x : Cyc L => x.circulant p.2 q.2) ⟨fun _ _ => rfl, rfl⟩ _).symm
  exact congrFun (congrFun (Cyc.circulant_mul (M p.1 j) (N j q.1)) p.2) q.2

theorem ker_expand (M : Matrix ι κ (Cyc L)) (v : κ × Fin L → Bool) :
    Ker (expand M) v ↔ mulVec M (blocks v) = 0 := by
  show mulVec (expand M) v = 0 ↔ _
  rw [mulVec_expand]
  exact ⟨fun h => funext fun i => funext fun r => congrFun h (i, r), fun h => by rw [h]; rfl⟩

/-- The kernel of an expansion has the dimension of the kernel over the ring. -/
theorem hasDim_ker_expand {M : Matrix ι κ (Cyc L)} {S : (κ → Cyc L) → Prop} {d : Nat}
    (h : HasDim S d) (hS : ∀ v, mulVec M v = 0 ↔ S v) : HasDim (Ker (expand M)) d :=
  h.equiv join_isAdd blocks_isAdd
    (fun x hx => ⟨(ker_expand M _).mpr ((hS x).mpr hx), rfl⟩)
    fun y hy => ⟨(hS _).mp ((ker_expand M y).mp hy), rfl⟩

/-- **Orthogonality of the binary code** of any lifted product over the cyclic ring. -/
theorem lifted_product_binary_orthogonal {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι']
    [FinType κ'] (A : Matrix ι κ (Cyc L)) (B : Matrix ι' κ' (Cyc L)) :
    mulMat (expand (lpX A B)) (transpose (expand (lpZ A B))) = 0 := by
  rw [transpose_expand, mulMat_expand, lifted_product_orthogonal]; rfl

/-- **Lifted-product dimension, general form.** The relations among the X checks and among the Z
checks are matrices killed on both sides, and their dimensions determine the logical dimension. -/
theorem lifted_product_dimension {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι']
    [FinType κ'] (A : Matrix ι κ (Cyc L)) (B : Matrix ι' κ' (Cyc L)) {x z : Nat}
    (hx : HasDim (JointKer (adjoint A) (adjoint B)) x) (hz : HasDim (JointKer A B) z) :
    logicalQubits (expand (lpX A B)) (expand (lpZ A B)) +
        (card ι * card ι' + card κ * card κ') * L =
      (card κ * card ι' + card ι * card κ') * L + (x + z) := by
  have h := logicalQubits_of_relations (lifted_product_binary_orthogonal A B) (x := x) (z := z)
    (by rw [transpose_expand]; exact hasDim_ker_expand hx (ker_adjoint_lpX A B))
    (by rw [transpose_expand]; exact hasDim_ker_expand hz (ker_adjoint_lpZ A B))
  simp only [card_prod, card_sum, card_fin, ← Nat.add_mul] at h
  exact h

end Expand

end QldpcKunneth



/-!
# The dimension of a cyclic two-block code

For polynomials `a` and `b` and a length `L`, the checks are `[A | B]` and `[Bᵀ | Aᵀ]` with `A` and
`B` the circulant matrices of `a` and `b`. The logical dimension is twice the degree of
`gcd(a, b, t ^ L - 1)`, for every `L ≥ 1`. No assumption on the parity of `L` is needed.
-/

namespace QldpcKunneth
open Poly Cyc

/-! ## Circulant matrices -/

/-- The circulant matrix of a polynomial, reduced modulo `t ^ L - 1`. -/
def circ (L : Nat) (a : Poly) : Matrix (Fin L) (Fin L) Bool := circulant (ofPoly L a)

/-- The polynomial `t ^ L a(1/t)` reduced modulo `t ^ L - 1`. -/
def antipode (L : Nat) (a : Poly) : Poly := toPoly (star (ofPoly L a))

/-- The common divisor of `a`, `b` and `t ^ L - 1`. -/
def common (L : Nat) (a b : Poly) : Poly := gcd (gcd a b) (modulus L)

section
variable {L : Nat} (hL : 0 < L)

theorem circ_apply (a : Poly) (i j : Fin L) :
    circ L a i j = coeff (rem a (modulus L)) (i - j).val := rfl

theorem common_dvd_modulus (a b : Poly) : common L a b ∣ modulus L := gcd_dvd_right _ _

theorem dvd_common_iff {d a b : Poly} : d ∣ common L a b ↔ d ∣ a ∧ d ∣ b ∧ d ∣ modulus L := by
  rw [common, dvd_gcd_iff, dvd_gcd_iff, and_assoc]

theorem common_self (a : Poly) : common L a a = gcd a (modulus L) := by
  rw [common, gcd_eq_left (dvd_refl a)]

include hL

theorem common_ne_zero (a b : Poly) : common L a b ≠ 0 :=
  ne_zero_of_dvd (modulus_ne_zero hL) (common_dvd_modulus a b)

theorem deg_common_le (a b : Poly) : deg (common L a b) ≤ L := by
  have := deg_le_of_dvd (modulus_ne_zero hL) (common_dvd_modulus (L := L) a b)
  rwa [deg_modulus hL] at this

/-- Every divisor of `t ^ L - 1` has constant term one, so `t` does not divide it. -/
theorem constant_term_of_dvd {d : Poly} (h : d ∣ modulus L) : coeff d 0 = true := by
  obtain ⟨e, he⟩ := h
  have h1 : coeff (modulus L) 0 = true := by
    rw [coeff_modulus, decide_eq_false (Nat.ne_of_gt hL)]; rfl
  have h2 : ∀ p q : Poly, coeff (p * q) 0 = (coeff p 0 && coeff q 0) := fun p q => by
    induction p using cons_induction with
    | h0 => rfl
    | h b p _ =>
      rw [cons_mul, coeff_add, coeff_cons_zero, coeff_cons_zero]
      cases b
      · rfl
      · exact add_zero (coeff q 0)
  rw [he, h2] at h1
  exact (Bool.and_eq_true_iff.mp h1).1

theorem circ_add (a b : Poly) (i j : Fin L) : circ L (a + b) i j = circ L a i j + circ L b i j := by
  rw [circ, ofPoly_add hL]; rfl

theorem circ_mul (a b : Poly) : mulMat (circ L a) (circ L b) = circ L (a * b) := by
  rw [circ, circ, circulant_mul, ← ofPoly_mul hL]; rfl

theorem circ_eq_iff {a b : Poly} : circ L a = circ L b ↔ modulus L ∣ a + b :=
  Iff.trans ⟨circulant_injective, fun h => by rw [circ, h]; rfl⟩ (ofPoly_eq_iff hL)

/-- The transpose of a circulant matrix is the circulant matrix of the antipode. -/
theorem circ_transpose (a : Poly) : transpose (circ L a) = circ L (antipode L a) := by
  rw [circ, circulant_transpose, circ, antipode, ofPoly_toPoly hL]; rfl

omit hL in
theorem antipode_coeff (a : Poly) (i : Fin L) :
    coeff (antipode L a) i.val = coeff (rem a (modulus L)) (opp i).val :=
  coeff_toPoly _ i

theorem antipode_antipode (a : Poly) : antipode L (antipode L a) = rem a (modulus L) := by
  rw [antipode, antipode, ofPoly_toPoly hL, star_star, toPoly_ofPoly hL]

/-! ## Ideals and annihilators -/

/-- An element of the ring lies in the ideal of a divisor of `t ^ L - 1` in dimension
`L - deg d`. -/
theorem hasDim_ideal {d : Poly} (hd : d ∣ modulus L) :
    HasDim (fun v : Cyc L => d ∣ toPoly v) (L - deg d) := by
  have hle := deg_le_of_dvd (modulus_ne_zero hL) hd
  rw [deg_modulus hL] at hle
  have h := hasDim_multiples (ne_zero_of_dvd (modulus_ne_zero hL) hd) (L - deg d)
  rw [Nat.add_sub_cancel' hle] at h
  refine h.equiv (ofPoly_isAdd hL) toPoly_isAdd (fun p hp => ?_)
    fun v hv => ⟨⟨hv, size_toPoly v⟩, ofPoly_toPoly hL v⟩
  have e : toPoly (ofPoly L p) = p := by
    rw [toPoly_ofPoly hL]
    refine rem_unique (modulus_ne_zero hL) (by rw [add_self]; exact dvd_zero _) ?_
    rw [size_modulus hL]; exact Nat.lt_succ_of_le hp.2
  exact ⟨by rw [e]; exact hp.1, e⟩

theorem ofPoly_mul_eq_zero (a : Poly) (v : Cyc L) :
    ofPoly L a * v = 0 ↔ modulus L ∣ a * toPoly v := by
  have e : ofPoly L a * v = ofPoly L (a * toPoly v) := by rw [ofPoly_mul hL, ofPoly_toPoly hL]
  rw [e, ← (ofPoly_isAdd hL).map_zero, ofPoly_eq_iff hL, add_zero]

/-- The elements killed by both `a` and `b` have dimension `deg gcd(a, b, t ^ L - 1)`. -/
theorem hasDim_annihilator (a b : Poly) :
    HasDim (fun v : Cyc L => ofPoly L a * v = 0 ∧ ofPoly L b * v = 0) (deg (common L a b)) := by
  obtain ⟨h, hh⟩ := common_dvd_modulus (L := L) a b
  have hg := common_ne_zero hL a b
  have hh0 : h ≠ 0 := fun e => modulus_ne_zero hL (by rw [hh, e, mul_zero])
  have hd : L - deg h = deg (common L a b) := by
    have := deg_mul hg hh0
    rw [← hh, deg_modulus hL] at this
    exact sub_of_add this.symm
  rw [← hd]
  refine (hasDim_ideal hL (d := h) ⟨common L a b, hh.trans (mul_comm _ _)⟩).congr fun v => ?_
  rw [ofPoly_mul_eq_zero hL, ofPoly_mul_eq_zero hL]
  constructor
  · rintro ⟨u, hu⟩
    have key : ∀ c, common L a b ∣ c → modulus L ∣ c * toPoly v := by
      rintro _ ⟨w, rfl⟩
      refine ⟨w * u, ?_⟩
      rw [hu]
      conv => rhs; rw [hh]
      simp only [mul_assoc, mul_left_comm]
    exact ⟨key a (dvd_common_iff.mp (dvd_refl _)).1, key b (dvd_common_iff.mp (dvd_refl _)).2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, hxy⟩ := bezout (gcd a b) (modulus L)
    obtain ⟨x', y', hxy'⟩ := bezout a b
    have e : common L a b * toPoly v =
        (x * x') * (a * toPoly v) + (x * y') * (b * toPoly v) + (y * toPoly v) * modulus L := by
      rw [common, hxy, hxy']
      simp only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]
    have h3 : modulus L ∣ common L a b * toPoly v := by
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_left _ h1) (dvd_mul_left _ h2))
        (dvd_mul_left _ (dvd_refl _))
    obtain ⟨u, hu⟩ := h3
    refine ⟨u, mul_left_cancel hg ?_⟩
    rw [hu]
    conv => lhs; rw [hh]
    exact mul_assoc _ _ _

/-- **Kernel dimension** of a circulant matrix. -/
theorem hasDim_ker_circ (a : Poly) : HasDim (Ker (circ L a)) (deg (gcd a (modulus L))) := by
  rw [← common_self]
  exact (hasDim_annihilator hL a a).congr fun v => ⟨And.left, fun h => ⟨h, h⟩⟩

/-- **Rank** of a circulant matrix. -/
theorem rank_circ (a : Poly) : rank (circ L a) = L - deg (gcd a (modulus L)) := by
  have h := rank_add_of_ker (hasDim_ker_circ hL a)
  rw [card_fin] at h
  exact (sub_of_add_left h).symm

end

/-! ## The two-block code -/

section
variable {ι κ κ' : Type}

/-- Two matrices side by side. -/
def hcat (M : Matrix ι κ Bool) (N : Matrix ι κ' Bool) : Matrix ι (κ ⊕ κ') Bool
  | i, .inl j => M i j
  | i, .inr j => N i j

end

/-- The X checks `[A | B]`. -/
def bicycleX (L : Nat) (a b : Poly) : Matrix (Fin L) (Fin L ⊕ Fin L) Bool :=
  hcat (circ L a) (circ L b)

/-- The Z checks `[Bᵀ | Aᵀ]`. -/
def bicycleZ (L : Nat) (a b : Poly) : Matrix (Fin L) (Fin L ⊕ Fin L) Bool :=
  hcat (transpose (circ L b)) (transpose (circ L a))

/-- **Orthogonality** for every length and every pair of polynomials. -/
theorem bicycle_orthogonal (L : Nat) (a b : Poly) :
    mulMat (bicycleX L a b) (transpose (bicycleZ L a b)) = 0 := funext fun i => funext fun k => by
  show sum _ = 0
  rw [sum_sumType]
  show mulMat (circulant (ofPoly L a)) (circulant (ofPoly L b)) i k +
    mulMat (circulant (ofPoly L b)) (circulant (ofPoly L a)) i k = 0
  rw [circulant_mul, circulant_mul, mul_comm (ofPoly L b), add_self]

section
variable {L : Nat} (hL : 0 < L)
include hL

/-- The image of `[A | B]` is the ideal generated by `gcd(a, b, t ^ L - 1)`. -/
theorem image_bicycleX (a b : Poly) (v : Cyc L) :
    Im (bicycleX L a b) v ↔ common L a b ∣ toPoly v := by
  have hval : ∀ x : Fin L ⊕ Fin L → Bool, mulVec (bicycleX L a b) x =
      (ofPoly L a * (fun i => x (.inl i) : Cyc L) + ofPoly L b * (fun i => x (.inr i) : Cyc L) :
        Cyc L) := fun x => funext fun i => sum_sumType _
  constructor
  · rintro ⟨x, hx⟩
    rw [hval] at hx
    generalize (fun i => x (.inl i) : Cyc L) = y at hx
    generalize (fun i => x (.inr i) : Cyc L) = z at hx
    have h1 : ofPoly L (a * toPoly y + b * toPoly z) = v := by
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_toPoly hL, ofPoly_toPoly hL]
      exact hx
    have h2 := dvd_toPoly_ofPoly hL (a * toPoly y + b * toPoly z)
    rw [h1] at h2
    obtain ⟨ha, hb, hm⟩ := dvd_common_iff.mp (dvd_refl (common L a b))
    have := dvd_add (dvd_add (dvd_mul_right (toPoly y) ha) (dvd_mul_right (toPoly z) hb))
      (dvd_trans hm h2)
    rwa [add_self_left] at this
  · rintro ⟨w, hw⟩
    obtain ⟨x, y, hxy⟩ := bezout (gcd a b) (modulus L)
    obtain ⟨x', y', hxy'⟩ := bezout a b
    refine ⟨fun
      | .inl i => ofPoly L (x * x' * w) i
      | .inr i => ofPoly L (x * y' * w) i, ?_⟩
    rw [hval]
    show ofPoly L a * ofPoly L (x * x' * w) + ofPoly L b * ofPoly L (x * y' * w) = v
    rw [← ofPoly_mul hL, ← ofPoly_mul hL, ← ofPoly_add hL, ← ofPoly_toPoly hL v,
      ofPoly_eq_iff hL, hw]
    refine ⟨y * w, ?_⟩
    rw [common, hxy, hxy']
    simp only [mul_add, mul_assoc, mul_comm, mul_left_comm]
    xor_ring

/-- **Rank of the X checks.** -/
theorem rank_bicycleX (a b : Poly) :
    rank (bicycleX L a b) = L - deg (common L a b) :=
  rank_eq_of_im ((hasDim_ideal hL (common_dvd_modulus a b)).congr fun v =>
    (image_bicycleX hL a b v).symm)

theorem hasDim_ker_transpose_bicycleZ (a b : Poly) :
    HasDim (Ker (transpose (bicycleZ L a b))) (deg (common L a b)) :=
  (hasDim_annihilator hL a b).congr fun v => by
    show _ ↔ mulVec _ v = 0
    rw [sumType_vec_eq_zero]
    exact ⟨fun h => ⟨congrFun h.2, congrFun h.1⟩, fun h => ⟨funext h.2, funext h.1⟩⟩

/-- **Rank of the Z checks.** -/
theorem rank_bicycleZ (a b : Poly) :
    rank (bicycleZ L a b) = L - deg (common L a b) := by
  have h := rank_add_of_ker (hasDim_ker_transpose_bicycleZ hL a b)
  rw [card_fin, rank_transpose] at h
  exact (sub_of_add_left h).symm

/-- Passing to antipodes does not change the degree of the common divisor. -/
theorem deg_common_antipode (a b : Poly) :
    deg (common L (antipode L b) (antipode L a)) = deg (common L a b) := by
  have h1 := rank_bicycleX hL (antipode L b) (antipode L a)
  rw [bicycleX, ← circ_transpose hL, ← circ_transpose hL] at h1
  have h2 := h1.symm.trans (rank_bicycleZ hL a b)
  have e1 := Nat.sub_add_cancel (deg_common_le hL (antipode L b) (antipode L a))
  have e2 := Nat.sub_add_cancel (deg_common_le hL a b)
  rw [h2] at e1
  exact Nat.add_left_cancel (e1.trans e2.symm)

/-- **The dimension law.** For every `L ≥ 1` and all polynomials `a` and `b`, the two-block code of
length `2 L` has exactly `2 deg gcd(a, b, t ^ L - 1)` logical qubits. -/
theorem bicycle_dimension (a b : Poly) :
    2 * L - rank (bicycleX L a b) - rank (bicycleZ L a b) =
      2 * deg (gcd (gcd a b) (modulus L)) := by
  have h := Nat.sub_add_cancel (deg_common_le hL a b)
  rw [rank_bicycleX hL, rank_bicycleZ hL]
  show _ = 2 * deg (common L a b)
  generalize deg (common L a b) = g at h ⊢
  generalize L - g = r at h ⊢
  rw [← h, Nat.mul_add, Nat.two_mul r, Nat.sub_sub, Nat.add_sub_cancel_left]

/-- The same law for the logical space itself: cycles of the X checks modulo the row space of the
Z checks. -/
theorem bicycle_homology (a b : Poly) :
    HasQuotDim (Ker (bicycleX L a b)) (Im (transpose (bicycleZ L a b)))
      (2 * deg (gcd (gcd a b) (modulus L))) := by
  have h := (css_dimension (bicycle_orthogonal L a b)).2
  rw [logicalQubits, card_sum, card_fin, ← Nat.two_mul, bicycle_dimension hL] at h
  exact h

end

end QldpcKunneth



/-!
# Lifted products of cyclic layered matrices

A cyclic layered matrix has arbitrary ring elements on its diagonal and the identity linking each
layer to the next. A vector of its kernel is determined by one layer. For two such matrices the
lifted product has twice as many logical qubits as the degree of a single common divisor, and when
both factors share a determinant this is twice the dimension of the kernel of one factor.
-/

namespace QldpcKunneth
open Poly Cyc

/-! ## Matrices with a kernel generated by one vector -/

section CyclicKernel
variable {R ι κ ι' κ' : Type} [StarCommRing R] [FinType κ] [FinType κ']

/-- The kernel of `A` consists of the multiples `z φ` of one vector with `d z = 0`, and `φ` has a
coordinate equal to one. -/
def CyclicKernel (A : Matrix ι κ R) (d : R) : Prop :=
  ∃ (j₀ : κ) (φ : κ → R), φ j₀ = 1 ∧
    ∀ x, mulVec A x = 0 ↔ d * x j₀ = 0 ∧ ∀ j, x j = φ j * x j₀

variable [Char2 R]

theorem hasDim_ker_of_cyclic {A : Matrix ι κ R} {d : R} (hA : CyclicKernel A d) {m : Nat}
    (h : HasDim (fun z : R => d * z = 0) m) : HasDim (fun x => mulVec A x = 0) m := by
  obtain ⟨j₀, φ, hφ, hA⟩ := hA
  refine h.equiv (f := fun z j => φ j * z) (g := fun x => x j₀)
    ⟨fun _ _ => funext fun _ => mul_add _ _ _, funext fun _ => mul_zero _⟩ ⟨fun _ _ => rfl, rfl⟩
    (fun z hz => ⟨(hA _).mpr ⟨?_, fun j => ?_⟩, ?_⟩)
    fun x hx => ⟨((hA x).mp hx).1, funext fun j => (((hA x).mp hx).2 j).symm⟩
  · show d * (φ j₀ * z) = 0
    rw [hφ, one_mul, hz]
  · show φ j * z = φ j * (φ j₀ * z)
    rw [hφ, one_mul]
  · show φ j₀ * z = z
    rw [hφ, one_mul]

theorem hasDim_jointKer_of_cyclic {A : Matrix ι κ R} {B : Matrix ι' κ' R} {d e : R}
    (hA : CyclicKernel A d) (hB : CyclicKernel B e) {m : Nat}
    (h : HasDim (fun z : R => d * z = 0 ∧ e * z = 0) m) : HasDim (JointKer A B) m := by
  obtain ⟨j₀, φ, hφ, hA⟩ := hA
  obtain ⟨l₀, ψ, hψ, hB⟩ := hB
  have hcol : ∀ Z, JointKer A B Z → ∀ l, mulVec A (fun j => Z (j, l)) = 0 :=
    fun Z hZ l => funext fun i => hZ.2 i l
  have hrow : ∀ Z, JointKer A B Z → ∀ j, mulVec B (fun l => Z (j, l)) = 0 :=
    fun Z hZ j => funext fun k => hZ.1 j k
  refine h.equiv (f := fun z p => φ p.1 * (ψ p.2 * z)) (g := fun Z => Z (j₀, l₀))
    ⟨fun _ _ => funext fun _ => ?_, funext fun _ => ?_⟩ ⟨fun _ _ => rfl, rfl⟩
    (fun z hz => ⟨⟨fun j k => ?_, fun i l => ?_⟩, ?_⟩)
    fun Z hZ => ⟨⟨((hA _).mp (hcol Z hZ l₀)).1, ((hB _).mp (hrow Z hZ j₀)).1⟩, funext fun p => ?_⟩
  · show φ _ * (ψ _ * (_ + _)) = φ _ * _ + φ _ * _
    rw [mul_add, mul_add]
  · show φ _ * (ψ _ * 0) = 0
    rw [mul_zero, mul_zero]
  · refine congrFun ((hB fun l => φ j * (ψ l * z)).mpr ⟨?_, fun l => ?_⟩) k
    · show e * (φ j * (ψ l₀ * z)) = 0
      rw [hψ, one_mul, mul_left_comm, hz.2, mul_zero]
    · show φ j * (ψ l * z) = ψ l * (φ j * (ψ l₀ * z))
      rw [hψ, one_mul, mul_left_comm]
  · refine congrFun ((hA fun j => φ j * (ψ l * z)).mpr ⟨?_, fun j => ?_⟩) i
    · show d * (φ j₀ * (ψ l * z)) = 0
      rw [hφ, one_mul, mul_left_comm, hz.1, mul_zero]
    · show φ j * (ψ l * z) = φ j * (φ j₀ * (ψ l * z))
      rw [hφ, one_mul]
  · show φ j₀ * (ψ l₀ * z) = z
    rw [hφ, hψ, one_mul, one_mul]
  · have h1 : Z (p.1, p.2) = φ p.1 * Z (j₀, p.2) := ((hA _).mp (hcol Z hZ p.2)).2 p.1
    have h2 : Z (j₀, p.2) = ψ p.2 * Z (j₀, l₀) := ((hB _).mp (hrow Z hZ j₀)).2 p.2
    exact (h1.trans (congrArg _ h2)).symm

end CyclicKernel

/-! ## Layered matrices -/

section Layered
variable {R : Type} [StarCommRing R]

/-- The product `a 0 * a 1 * ... * a (k - 1)`. -/
def prodTo (a : Nat → R) : Nat → R
  | 0 => 1
  | k + 1 => a k * prodTo a k

theorem prodTo_congr {a b : Nat → R} : ∀ {n : Nat}, (∀ i, i < n → a i = b i) →
    prodTo a n = prodTo b n
  | 0, _ => rfl
  | n + 1, h => by
    rw [prodTo, prodTo, h n (Nat.lt_succ_self n),
      prodTo_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem prodTo_front (a : Nat → R) : ∀ n, prodTo a (n + 1) = prodTo (fun i => a (i + 1)) n * a 0
  | 0 => by rw [prodTo, prodTo, prodTo, mul_one, one_mul]
  | n + 1 => by rw [prodTo, prodTo_front a n, prodTo, mul_assoc]

theorem prodTo_reverse : ∀ (n : Nat) (a : Nat → R),
    prodTo (fun i => a (n - i)) (n + 1) = prodTo a (n + 1)
  | 0, _ => rfl
  | n + 1, a => by
    rw [prodTo_front, prodTo]
    show prodTo (fun i => a (n + 1 - (i + 1))) (n + 1) * a (n + 1 - 0) = _
    rw [prodTo_congr (b := fun i => a (n - i)) fun i _ => by rw [Nat.succ_sub_succ],
      prodTo_reverse n a, mul_comm]; rfl

theorem star_prodTo (a : Nat → R) : ∀ n, star (prodTo a n) = prodTo (fun i => star (a i)) n
  | 0 => star_one
  | n + 1 => by rw [prodTo, star_mul, star_prodTo a n]; rfl

/-- The layer after `i`, cyclically. -/
def next {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else 0

/-- The layered matrix with `n + 1` layers: `a i` on the diagonal and one from each layer to the
next. With one layer the single entry is `a 0 + 1`. -/
def layered (n : Nat) (a : Nat → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => a i.val * delta i j + delta (next i) j

/-- The determinant of `layered n a`, up to sign: the product of the diagonal plus one. -/
def layeredDet (n : Nat) (a : Nat → R) : R := prodTo a (n + 1) + 1

theorem star_layeredDet (n : Nat) (a : Nat → R) :
    star (layeredDet n a) = layeredDet n fun i => star (a i) := by
  rw [layeredDet, star_add, star_one, star_prodTo]; rfl

theorem adjoint_layered (n : Nat) (a : Nat → R) :
    adjoint (layered n a) = transpose (layered n fun i => star (a i)) :=
  funext fun j => funext fun i => by
    show star (a i.val * delta i j + delta (next i) j) = star (a i.val) * delta i j + delta (next i) j
    rw [star_add, star_mul, star_delta, star_delta]

theorem adjoint_transpose_layered (n : Nat) (a : Nat → R) :
    adjoint (transpose (layered n a)) = layered n fun i => star (a i) :=
  funext fun i => funext fun j => congrFun (congrFun (adjoint_layered n a) j) i

variable [Char2 R]

/-- The kernel equations of a layered matrix, solved from the first layer. -/
theorem solve_layers {n : Nat} (a : Nat → R) (x : Fin (n + 1) → R) :
    (∀ i, a i.val * x i + x (next i) = 0) ↔
      layeredDet n a * x 0 = 0 ∧ ∀ j, x j = prodTo a j.val * x 0 := by
  constructor
  · intro h
    have step : ∀ (k : Nat) (hk : k < n + 1), x ⟨k, hk⟩ = prodTo a k * x 0 := by
      intro k
      induction k with
      | zero => exact fun _ => (one_mul _).symm
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt_succ hk
        have h1 := h ⟨k, Nat.lt_succ_of_lt hk'⟩
        have e : next (n := n) ⟨k, Nat.lt_succ_of_lt hk'⟩ = ⟨k + 1, hk⟩ := by
          simp only [next, hk', ↓reduceDIte]
        rw [e, ih] at h1
        rw [← eq_of_add_eq_zero h1, prodTo, mul_assoc]
    have h1 := h ⟨n, Nat.lt_succ_self n⟩
    have e : next (n := n) ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      simp only [next, Nat.lt_irrefl, ↓reduceDIte]
    rw [e, step n (Nat.lt_succ_self n)] at h1
    exact ⟨by rw [layeredDet, add_mul, one_mul, prodTo, mul_assoc]; exact h1,
      fun j => step j.val j.isLt⟩
  · rintro ⟨h, hx⟩ i
    by_cases hi : i.val < n
    · have e : next i = ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := by simp only [next, hi, ↓reduceDIte]
      rw [e, hx i, hx ⟨i.val + 1, _⟩]
      show _ + a i.val * prodTo a i.val * x 0 = 0
      rw [mul_assoc, add_self]
    · have e : next i = 0 := by simp only [next, hi, ↓reduceDIte]
      have hn : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
      rw [e, hx i, hn, ← mul_assoc]
      rw [layeredDet, add_mul, one_mul, prodTo] at h
      exact h

theorem cyclicKernel_layered (n : Nat) (a : Nat → R) :
    CyclicKernel (layered n a) (layeredDet n a) := by
  refine ⟨0, fun j => prodTo a j.val, rfl, fun x => Iff.trans ?_ (solve_layers a x)⟩
  have e : ∀ i, mulVec (layered n a) x i = a i.val * x i + x (next i) := fun i => by
    show sum (fun j => (a i.val * delta i j + delta (next i) j) * x j) = _
    simp only [add_mul, mul_assoc, sum_add, ← mul_sum]
    rw [sum_delta_mul, sum_delta_mul]
  exact ⟨fun h i => (e i).symm.trans (congrFun h i), fun h => funext fun i => (e i).trans (h i)⟩

/-- The layers in the opposite order. -/
def rev {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) := ⟨n - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

omit [StarCommRing R] [Char2 R] in
theorem rev_rev {n : Nat} (i : Fin (n + 1)) : rev (rev i) = i :=
  Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt))

omit [StarCommRing R] [Char2 R] in
theorem next_rev {n : Nat} (i j : Fin (n + 1)) : next i = rev j ↔ i = rev (next j) := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  by_cases h1 : i.val < n <;> by_cases h2 : j.val < n
  · have e1 : next i = ⟨i.val + 1, Nat.succ_lt_succ h1⟩ := by simp only [next, h1, ↓reduceDIte]
    have e2 : next j = ⟨j.val + 1, Nat.succ_lt_succ h2⟩ := by simp only [next, h2, ↓reduceDIte]
    rw [e1, e2]
    refine ⟨fun h => Fin.ext ?_, fun h => Fin.ext ?_⟩
    · have := Fin.mk.inj h
      show i.val = n - (j.val + 1)
      rw [Nat.sub_succ, ← this]; rfl
    · have : i.val = n - (j.val + 1) := congrArg Fin.val h
      show i.val + 1 = n - j.val
      rw [this, Nat.sub_succ]
      exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h2)
  · have e1 : next i = ⟨i.val + 1, Nat.succ_lt_succ h1⟩ := by simp only [next, h1, ↓reduceDIte]
    have e2 : next j = 0 := by simp only [next, h2, ↓reduceDIte]
    have hn : j.val = n := Nat.le_antisymm hj (Nat.le_of_not_lt h2)
    rw [e1, e2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : i.val + 1 = n - j.val := Fin.mk.inj h
      rw [hn, Nat.sub_self] at this; exact nomatch this
    · have : i.val = n - 0 := congrArg Fin.val h
      rw [this] at h1; exact absurd h1 (Nat.lt_irrefl _)
  · have e1 : next i = 0 := by simp only [next, h1, ↓reduceDIte]
    have e2 : next j = ⟨j.val + 1, Nat.succ_lt_succ h2⟩ := by simp only [next, h2, ↓reduceDIte]
    have hn : i.val = n := Nat.le_antisymm hi (Nat.le_of_not_lt h1)
    rw [e1, e2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : 0 = n - j.val := congrArg Fin.val h
      exact absurd this (Nat.ne_of_lt (Nat.sub_pos_of_lt h2))
    · have : i.val = n - (j.val + 1) := congrArg Fin.val h
      rw [hn] at this
      exact absurd this (Nat.ne_of_gt (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)
        (Nat.succ_pos _)))
  · have e1 : next i = 0 := by simp only [next, h1, ↓reduceDIte]
    have e2 : next j = 0 := by simp only [next, h2, ↓reduceDIte]
    have hn : i.val = n := Nat.le_antisymm hi (Nat.le_of_not_lt h1)
    have hm : j.val = n := Nat.le_antisymm hj (Nat.le_of_not_lt h2)
    rw [e1, e2]
    exact ⟨fun _ => Fin.ext hn, fun _ => Fin.ext (by show 0 = n - j.val; rw [hm, Nat.sub_self])⟩

theorem cyclicKernel_transpose_layered (n : Nat) (a : Nat → R) :
    CyclicKernel (transpose (layered n a)) (layeredDet n a) := by
  have hd : layeredDet n (fun i => a (n - i)) = layeredDet n a := by
    rw [layeredDet, prodTo_reverse]; rfl
  refine ⟨rev 0, fun j => prodTo (fun i => a (n - i)) (rev j).val, ?_, fun x => ?_⟩
  · show prodTo _ (rev (rev 0)).val = 1
    rw [rev_rev]; rfl
  · have h := solve_layers (n := n) (fun i => a (n - i)) fun j => x (rev j)
    rw [hd] at h
    have e : ∀ j, mulVec (transpose (layered n a)) x (rev j) =
        a (n - j.val) * x (rev j) + x (rev (next j)) := fun j => by
      show sum (fun i => (a i.val * delta i (rev j) + delta (next i) (rev j)) * x i) = _
      have e1 : ∀ i : Fin (n + 1), (delta (next i) (rev j) : R) = delta (rev (next j)) i :=
        fun i => by
          by_cases hi : next i = rev j
          · rw [hi, delta_self, ← (next_rev i j).mp hi, delta_self]
          · rw [delta_ne hi, delta_ne fun h' => hi ((next_rev i j).mpr h'.symm)]
      simp only [e1, add_mul, sum_add]
      rw [sum_delta_mul]
      refine congrArg (· + _) ?_
      refine (sum_single _ (rev j) fun i hi => ?_).trans ?_
      · rw [delta_ne hi, mul_zero, zero_mul]
      · rw [delta_self, mul_one]; rfl
    refine Iff.trans ⟨fun h i => ?_, fun h => funext fun i => ?_⟩ (h.trans (and_congr Iff.rfl ?_))
    · exact (e i).symm.trans (congrFun h (rev i))
    · have := (e (rev i)).trans (h (rev i))
      rwa [rev_rev] at this
    · refine ⟨fun h j => ?_, fun h j => ?_⟩
      · have := h (rev j)
        rwa [rev_rev] at this
      · have : x (rev j) = prodTo (fun i => a (n - i)) (rev (rev j)).val * x (rev 0) := h (rev j)
        rwa [rev_rev] at this

end Layered

/-! ## The dimension law -/

section Law
variable {L : Nat} (hL : 0 < L) {ι ι' : Type} [FinType ι] [FinType ι']

/-- A square matrix over the cyclic ring whose kernel, and that of its conjugate transpose, are
generated by one vector with annihilator given by the polynomial `d`. -/
def CyclicPair (A : Matrix ι ι (Cyc L)) (d : Poly) : Prop :=
  CyclicKernel A (ofPoly L d) ∧ CyclicKernel (adjoint A) (star (ofPoly L d))

include hL

omit [FinType ι] [FinType ι'] in
theorem hasDim_star_annihilator (d e : Poly) :
    HasDim (fun z : Cyc L => star (ofPoly L d) * z = 0 ∧ star (ofPoly L e) * z = 0)
      (deg (common L d e)) := by
  have hs : IsAdd (star : Cyc L → Cyc L) := ⟨star_add, star_zero⟩
  have key : ∀ x z : Cyc L, x * z = 0 → star x * star z = 0 := fun x z h => by
    rw [← star_mul, h, star_zero]
  refine (hasDim_annihilator hL d e).equiv hs hs
    (fun z hz => ⟨⟨key _ _ hz.1, key _ _ hz.2⟩, star_star z⟩)
    fun z hz => ⟨⟨?_, ?_⟩, star_star z⟩
  · have := key _ _ hz.1; rwa [star_star] at this
  · have := key _ _ hz.2; rwa [star_star] at this

/-- The kernel dimension of the binary expansion of one factor. -/
theorem hasDim_ker_factor {A : Matrix ι ι (Cyc L)} {d : Poly} (hA : CyclicPair A d) :
    HasDim (Ker (expand A)) (deg (gcd d (modulus L))) := by
  rw [← common_self]
  refine hasDim_ker_expand (hasDim_ker_of_cyclic hA.1 ((hasDim_annihilator hL d d).congr fun v =>
    ⟨And.left, fun h => ⟨h, h⟩⟩)) fun _ => Iff.rfl

/-- **Dimension of a lifted product of matrices with cyclic kernels.** -/
theorem lifted_product_dimension_cyclic {A : Matrix ι ι (Cyc L)} {B : Matrix ι' ι' (Cyc L)}
    {d e : Poly} (hA : CyclicPair A d) (hB : CyclicPair B e) :
    logicalQubits (expand (lpX A B)) (expand (lpZ A B)) = 2 * deg (common L d e) := by
  have h := lifted_product_dimension A B
    (hasDim_jointKer_of_cyclic hA.2 hB.2 (hasDim_star_annihilator hL d e))
    (hasDim_jointKer_of_cyclic hA.1 hB.1 (hasDim_annihilator hL d e))
  simp only [← Nat.two_mul] at h
  rw [Nat.add_comm (_ * L)] at h
  exact Nat.add_right_cancel h

/-- Each check matrix of that product has as many relations as the degree of the common divisor. -/
theorem lifted_product_ranks_cyclic {A : Matrix ι ι (Cyc L)} {B : Matrix ι' ι' (Cyc L)}
    {d e : Poly} (hA : CyclicPair A d) (hB : CyclicPair B e) :
    deg (common L d e) + rank (expand (lpX A B)) = card ι * card ι' * L ∧
      deg (common L d e) + rank (expand (lpZ A B)) = card ι * card ι' * L := by
  have hx := rank_add_of_ker (M := transpose (expand (lpX A B))) (by
    rw [transpose_expand]
    exact hasDim_ker_expand (hasDim_jointKer_of_cyclic hA.2 hB.2 (hasDim_star_annihilator hL d e))
      (ker_adjoint_lpX A B))
  have hz := rank_add_of_ker (M := transpose (expand (lpZ A B))) (by
    rw [transpose_expand]
    exact hasDim_ker_expand (hasDim_jointKer_of_cyclic hA.1 hB.1 (hasDim_annihilator hL d e))
      (ker_adjoint_lpZ A B))
  rw [rank_transpose, card_prod, card_prod, card_fin] at hx hz
  exact ⟨hx, hz⟩

omit [FinType ι] [FinType ι'] in
theorem ofPoly_prodTo (a : Nat → Poly) : ∀ n,
    ofPoly L (prodTo a n) = prodTo (fun i => ofPoly L (a i)) n
  | 0 => ofPoly_one hL
  | n + 1 => by rw [prodTo, ofPoly_mul hL, ofPoly_prodTo a n]; rfl

omit [FinType ι] [FinType ι'] in
theorem ofPoly_layeredDet (n : Nat) (a : Nat → Poly) :
    ofPoly L (layeredDet n a) = layeredDet n fun i => ofPoly L (a i) := by
  rw [layeredDet, ofPoly_add hL, ofPoly_prodTo hL, ofPoly_one hL]; rfl

/-- The layered matrix of a list of polynomials. -/
def layer (L n : Nat) (a : Nat → Poly) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Cyc L) :=
  layered n fun i => ofPoly L (a i)

omit [FinType ι] [FinType ι'] in
theorem cyclicPair_layer (n : Nat) (a : Nat → Poly) :
    CyclicPair (layer L n a) (layeredDet n a) := by
  refine ⟨?_, ?_⟩
  · rw [ofPoly_layeredDet hL]; exact cyclicKernel_layered n _
  · rw [ofPoly_layeredDet hL, star_layeredDet, layer, adjoint_layered]
    exact cyclicKernel_transpose_layered n _

omit [FinType ι] [FinType ι'] in
theorem cyclicPair_transpose_layer (n : Nat) (a : Nat → Poly) :
    CyclicPair (transpose (layer L n a)) (layeredDet n a) := by
  refine ⟨?_, ?_⟩
  · rw [ofPoly_layeredDet hL]; exact cyclicKernel_transpose_layered n _
  · rw [ofPoly_layeredDet hL, star_layeredDet, layer, adjoint_transpose_layered]
    exact cyclicKernel_layered n _

omit [FinType ι] [FinType ι'] in
/-- **Lifted products of layered matrices.** For any numbers of layers and any diagonal entries, the
dimension is twice the degree of the common divisor of the two determinants and `t ^ L - 1`. -/
theorem layered_product_dimension (m n : Nat) (a b : Nat → Poly) :
    logicalQubits (expand (lpX (layer L m a) (layer L n b)))
        (expand (lpZ (layer L m a) (layer L n b))) =
      2 * deg (gcd (gcd (layeredDet m a) (layeredDet n b)) (modulus L)) :=
  lifted_product_dimension_cyclic hL (cyclicPair_layer hL m a) (cyclicPair_layer hL n b)

omit [FinType ι] [FinType ι'] in
/-- **The law `k = 2K`.** For a layered matrix `P`, the lifted products of `P` with itself and with
its transpose have twice as many logical qubits as the kernel dimension `K` of the binary expansion
of `P`. -/
theorem two_K_law (n : Nat) (a : Nat → Poly) :
    ∃ K, HasDim (Ker (expand (layer L n a))) K ∧
      logicalQubits (expand (lpX (layer L n a) (layer L n a)))
        (expand (lpZ (layer L n a) (layer L n a))) = 2 * K ∧
      logicalQubits (expand (lpX (layer L n a) (transpose (layer L n a))))
        (expand (lpZ (layer L n a) (transpose (layer L n a)))) = 2 * K := by
  have h := cyclicPair_layer hL n a
  refine ⟨_, hasDim_ker_factor hL h, ?_, ?_⟩
  · rw [lifted_product_dimension_cyclic hL h h, common_self]
  · rw [lifted_product_dimension_cyclic hL h (cyclicPair_transpose_layer hL n a), common_self]

end Law

end QldpcKunneth



/-!
# Hypergraph products

Over the field with two elements the lifted product is the hypergraph product. The matrices killed
on both sides form the tensor product of the two kernels, which gives the Künneth formula for the
logical dimension.
-/

namespace QldpcKunneth

variable {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

omit [FinType ι] [FinType κ] in
omit [FinType ι'] in
/-- Matrices with columns in the span of `l` and rows in the kernel of `B`. -/
theorem hasDim_tensor (B : Matrix ι' κ' Bool) {b : Nat} (hB : HasDim (Ker B) b)
    [DecidableEq (κ → Bool)] : ∀ l : List (κ → Bool), Indep l →
    HasDim (fun Z : κ × κ' → Bool => (∀ k, Span l fun j => Z (j, k)) ∧
      ∀ j, Ker B fun k => Z (j, k)) (l.length * b)
  | [], _ => by
    rw [List.length_nil, Nat.zero_mul]
    refine hasDim_zero.congr fun Z => ⟨fun h => ?_, fun h => ?_⟩
    · rw [show Z = 0 from h]
      exact ⟨fun _ => rfl, fun _ => (mulVec_isAdd B).map_zero⟩
    · exact funext fun p => congrFun (h.1 p.2) p.1
  | c :: l, hi => by
    have ih := (hasDim_tensor B hB l hi.2).prod hB
    rw [List.length_cons, Nat.succ_mul]
    let f : (κ × κ' → Bool) × (κ' → Bool) → (κ × κ' → Bool) :=
      fun p q => p.1 q + c q.1 * p.2 q.2
    have hf : IsAdd f := IsAdd.of_add fun x y => funext fun q => by
      show x.1 q + y.1 q + c q.1 * (x.2 q.2 + y.2 q.2) = _
      rw [mul_add, add_swap]; rfl
    have hsm : ∀ (t : Bool) (z : κ → Bool), (fun j => z j + c j * t) = if t then z + c else z := by
      intro t z
      cases t
      · exact funext fun j => (congrArg _ (mul_zero _)).trans (add_zero _)
      · exact funext fun j => congrArg _ (mul_one _)
    refine (ih.map hf fun x hx h0 => ?_).congr fun Z => ⟨?_, fun hZ => ?_⟩
    · have h2 : x.2 = 0 := funext fun k => by
        have e : (fun j => x.1 (j, k) + c j * x.2 k) = 0 := funext fun j => congrFun h0 (j, k)
        rw [hsm] at e
        cases ht : x.2 k with
        | false => rfl
        | true =>
          rw [ht] at e
          have e' : (fun j => x.1 (j, k)) = c := eq_of_add_eq_zero e
          exact absurd (e' ▸ hx.1.1 k) hi.1
      refine Prod.ext (funext fun q => ?_) h2
      have := congrFun h0 q
      rw [show f x q = x.1 q + c q.1 * x.2 q.2 from rfl, h2] at this
      rwa [show c q.1 * (0 : κ' → Bool) q.2 = 0 from mul_zero _, add_zero] at this
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨fun k => ?_, fun j => ?_⟩
      · show Span (c :: l) fun j => x.1 (j, k) + c j * x.2 k
        rw [hsm]
        cases x.2 k with
        | false => exact Or.inl (h1 k)
        | true => exact span_add (Or.inl (h1 k)) (span_head c l)
      · show mulVec B ((fun k => x.1 (j, k)) + fun k => c j * x.2 k) = 0
        rw [(mulVec_isAdd B).map_add, show mulVec B (fun k => x.1 (j, k)) = 0 from h2 j, zero_add]
        cases c j with
        | false =>
          rw [show (fun k => false * x.2 k) = 0 from funext fun k => zero_mul _]
          exact (mulVec_isAdd B).map_zero
        | true =>
          rw [show (fun k => true * x.2 k) = x.2 from funext fun k => one_mul _]
          exact h3
    · let t : κ' → Bool := fun k => !inSpan l fun j => Z (j, k)
      let W : κ × κ' → Bool := fun q => Z q + c q.1 * t q.2
      have hW : ∀ k, Span l fun j => W (j, k) := fun k => by
        show Span l fun j => Z (j, k) + c j * t k
        rw [hsm]
        show Span l (if (!inSpan l fun j => Z (j, k)) then _ else _)
        cases hs : inSpan l fun j => Z (j, k) with
        | true => exact inSpan_iff.mp hs
        | false =>
          refine (hZ.1 k).resolve_left fun h => ?_
          rw [inSpan_iff.mpr h] at hs; exact nomatch hs
      have ht : Ker B t := funext fun i => by
        cases hv : mulVec B t i with
        | false => rfl
        | true =>
          refine absurd ?_ hi.1
          have e : (sum fun k => fun j => B i k * W (j, k)) = c := funext fun j => by
            rw [sum_apply]
            show sum (fun k => B i k * (Z (j, k) + c j * t k)) = _
            have h0 : sum (fun k => B i k * Z (j, k)) = 0 := congrFun (hZ.2 j) i
            have h1 : sum (fun k => B i k * t k) = true := hv
            simp only [mul_add, sum_add, mul_left_comm (B i _) (c j), ← mul_sum]
            rw [h0, h1, zero_add]; exact mul_one _
          rw [← e]
          have hl : ∀ m : List κ', Span l (listSum (fun k => fun j => B i k * W (j, k)) m) := by
            intro m
            induction m with
            | nil => exact span_zero l
            | cons k m ihm =>
              refine span_add ?_ ihm
              show Span l fun j => B i k * W (j, k)
              cases B i k with
              | false =>
                rw [show (fun j => false * W (j, k)) = 0 from funext fun j => zero_mul _]
                exact span_zero l
              | true =>
                rw [show (fun j => true * W (j, k)) = fun j => W (j, k) from
                  funext fun j => one_mul _]
                exact hW k
          exact hl _
      refine ⟨(W, t), ⟨⟨hW, fun j => ?_⟩, ht⟩, funext fun q => ?_⟩
      · show mulVec B ((fun k => Z (j, k)) + fun k => c j * t k) = 0
        rw [(mulVec_isAdd B).map_add, show mulVec B (fun k => Z (j, k)) = 0 from hZ.2 j, zero_add]
        cases c j with
        | false =>
          rw [show (fun k => false * t k) = 0 from funext fun k => zero_mul _]
          exact (mulVec_isAdd B).map_zero
        | true =>
          rw [show (fun k => true * t k) = t from funext fun k => one_mul _]
          exact ht
      · show Z q + c q.1 * t q.2 + c q.1 * t q.2 = Z q
        exact add_self_right _ _

omit [FinType ι] in
omit [FinType ι'] in
/-- Over a field, the matrices killed on both sides have the product dimension. -/
theorem hasDim_jointKer {A : Matrix ι κ Bool} {B : Matrix ι' κ' Bool} {a b : Nat}
    (hA : HasDim (Ker A) a) (hB : HasDim (Ker B) b) : HasDim (JointKer A B) (a * b) := by
  obtain ⟨l, rfl, hi, hs⟩ := hA
  refine (hasDim_tensor B hB l hi).congr fun Z => ?_
  constructor
  · exact fun h => ⟨fun j k => congrFun (h.2 j) k, fun i k => congrFun ((hs _).mpr (h.1 k)) i⟩
  · exact fun h => ⟨fun k => (hs _).mp (funext fun i => h.2 i k), fun j => funext fun k => h.1 j k⟩

/-- Orthogonality of the hypergraph product. -/
theorem hypergraph_product_orthogonal (A : Matrix ι κ Bool) (B : Matrix ι' κ' Bool) :
    mulMat (lpX A B) (transpose (lpZ A B)) = 0 := lifted_product_orthogonal A B

/-- **Künneth formula.** The logical dimension of the hypergraph product of any two binary matrices
is `dim ker A * dim ker Bᵀ + dim ker Aᵀ * dim ker B`. -/
theorem hypergraph_product_dimension {A : Matrix ι κ Bool} {B : Matrix ι' κ' Bool}
    {a b a' b' : Nat} (hA : HasDim (Ker A) a) (hB : HasDim (Ker B) b)
    (hA' : HasDim (Ker (transpose A)) a') (hB' : HasDim (Ker (transpose B)) b') :
    logicalQubits (lpX A B) (lpZ A B) = a * b' + a' * b := by
  have h := logicalQubits_of_relations (hypergraph_product_orthogonal A B)
    ((hasDim_jointKer hA' hB').congr fun Y => (ker_adjoint_lpX A B Y).symm)
    ((hasDim_jointKer hA hB).congr fun Z => (ker_adjoint_lpZ A B Z).symm)
  have r1 := rank_add_of_ker hA
  have r2 := rank_add_of_ker hB
  have r3 := rank_add_of_ker hA'
  have r4 := rank_add_of_ker hB'
  rw [rank_transpose] at r3 r4
  rw [card_prod, card_prod, card_sum, card_prod, card_prod, ← r1, ← r2, ← r3, ← r4] at h
  generalize logicalQubits (lpX A B) (lpZ A B) = k at h ⊢
  generalize rank A = r at h
  generalize rank B = s at h
  refine Nat.add_right_cancel (h.trans ?_)
  simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The square case: a square matrix with kernel dimension `K` and its transpose give `2 K²`. -/
theorem hypergraph_product_square {A : Matrix ι ι Bool} {K : Nat} (hA : HasDim (Ker A) K) :
    logicalQubits (lpX A (transpose A)) (lpZ A (transpose A)) = 2 * K ^ 2 := by
  have h1 := rank_add_of_ker hA
  have hA' : HasDim (Ker (transpose A)) K := ker_of_rank _ (by rw [rank_transpose]; exact h1)
  rw [hypergraph_product_dimension hA hA' hA' hA, ← Nat.two_mul, Nat.pow_succ, Nat.pow_one]

/-- The ranks in the square case: each check matrix has `K²` relations. -/
theorem hypergraph_product_square_ranks {A : Matrix ι ι Bool} {K : Nat} (hA : HasDim (Ker A) K) :
    K * K + rank (lpX A (transpose A)) = card ι * card ι ∧
      K * K + rank (lpZ A (transpose A)) = card ι * card ι := by
  have h1 := rank_add_of_ker hA
  have hA' : HasDim (Ker (transpose A)) K := ker_of_rank _ (by rw [rank_transpose]; exact h1)
  have hx := rank_add_of_ker (M := transpose (lpX A (transpose A)))
    ((hasDim_jointKer hA' hA).congr fun Y => (ker_adjoint_lpX A (transpose A) Y).symm)
  have hz := rank_add_of_ker (M := transpose (lpZ A (transpose A)))
    ((hasDim_jointKer hA hA').congr fun Z => (ker_adjoint_lpZ A (transpose A) Z).symm)
  rw [rank_transpose, card_prod] at hx hz
  exact ⟨hx, hz⟩

end QldpcKunneth



/-!
# Lifted products of arbitrary square matrices

Row and column additions bring every matrix of polynomials to diagonal form by Euclid's algorithm.
They do not change the dimension of the space of matrices killed on both sides. The logical
dimension of a lifted product is therefore a sum over pairs of diagonal entries.
-/

namespace QldpcKunneth
open Poly Cyc

/-! ## Elementary operations -/

section Elementary
variable {R ι κ ι' κ' : Type} [StarCommRing R] [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

/-- Add `c` times row `i` to row `i'`. -/
def rowAdd (M : Matrix ι κ R) (i i' : ι) (c : R) : Matrix ι κ R :=
  fun x j => M x j + delta x i' * (c * M i j)

/-- Add `c` times column `j` to column `j'`. -/
def colAdd (M : Matrix ι κ R) (j j' : κ) (c : R) : Matrix ι κ R :=
  fun i x => M i x + delta x j' * (c * M i j)

/-- Matrices related by a sequence of row and column additions between different lines. -/
inductive Reach : Matrix ι κ R → Matrix ι κ R → Prop
  | refl (M) : Reach M M
  | row {M N} (i i' : ι) (c : R) : i ≠ i' → Reach M N → Reach M (rowAdd N i i' c)
  | col {M N} (j j' : κ) (c : R) : j ≠ j' → Reach M N → Reach M (colAdd N j j' c)

theorem Reach.trans {M N P : Matrix ι κ R} (h : Reach M N) (g : Reach N P) : Reach M P := by
  induction g with
  | refl => exact h
  | row i i' c hi _ ih => exact .row i i' c hi ih
  | col j j' c hj _ ih => exact .col j j' c hj ih

omit [FinType κ] in
theorem rowAdd_ne (M : Matrix ι κ R) (i i' : ι) (c : R) {x : ι} (h : x ≠ i') (j : κ) :
    rowAdd M i i' c x j = M x j := by
  show _ + _ * _ = _
  rw [delta_ne h, zero_mul, add_zero]

omit [FinType κ] in
theorem rowAdd_eq (M : Matrix ι κ R) (i i' : ι) (c : R) (j : κ) :
    rowAdd M i i' c i' j = M i' j + c * M i j := by
  show _ + _ * _ = _
  rw [delta_self, one_mul]

omit [FinType ι] in
theorem colAdd_ne (M : Matrix ι κ R) (j j' : κ) (c : R) {x : κ} (h : x ≠ j') (i : ι) :
    colAdd M j j' c i x = M i x := by
  show _ + _ * _ = _
  rw [delta_ne h, zero_mul, add_zero]

omit [FinType ι] in
theorem colAdd_eq (M : Matrix ι κ R) (j j' : κ) (c : R) (i : ι) :
    colAdd M j j' c i j' = M i j' + c * M i j := by
  show _ + _ * _ = _
  rw [delta_self, one_mul]

theorem Reach.adjoint {M N : Matrix ι κ R} (h : Reach M N) :
    Reach (QldpcKunneth.adjoint M) (QldpcKunneth.adjoint N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : QldpcKunneth.adjoint (rowAdd N i i' c) =
        colAdd (QldpcKunneth.adjoint N) i i' (star c) := funext fun j => funext fun x => by
      show star (N x j + delta x i' * (c * N i j)) = star (N x j) + _ * (_ * star (N i j))
      rw [star_add, star_mul, star_mul, star_delta]
    rw [e]; exact .col i i' _ hi ih
  | @col N j j' c hj _ ih =>
    have e : QldpcKunneth.adjoint (colAdd N j j' c) =
        rowAdd (QldpcKunneth.adjoint N) j j' (star c) := funext fun x => funext fun i => by
      show star (N i x + delta x j' * (c * N i j)) = star (N i x) + _ * (_ * star (N i j))
      rw [star_add, star_mul, star_mul, star_delta]
    rw [e]; exact .row j j' _ hj ih

variable [Char2 R]

omit [FinType κ] in
theorem rowAdd_rowAdd (M : Matrix ι κ R) {i i' : ι} (h : i ≠ i') (c : R) :
    rowAdd (rowAdd M i i' c) i i' c = M := funext fun x => funext fun j => by
  show rowAdd M i i' c x j + delta x i' * (c * rowAdd M i i' c i j) = _
  rw [rowAdd_ne M i i' c h]
  exact add_self_right _ _

/-! ## Invariance of the two-sided kernel -/

omit [Char2 R] in
/-- The kernel is unchanged by a row addition. -/
theorem sum_rowAdd (M : Matrix ι κ R) (i i' : ι) (c : R) (x : κ → R) (y : ι) :
    sum (fun j => rowAdd M i i' c y j * x j) =
      sum (fun j => M y j * x j) + delta y i' * (c * sum fun j => M i j * x j) := by
  simp only [rowAdd, add_mul, sum_add, mul_assoc, ← mul_sum]

omit [FinType ι'] in
omit [Char2 R] in
theorem jointKer_rowAdd {A : Matrix ι κ R} {B : Matrix ι' κ' R} {i i' : ι} (c : R)
    {Z : κ × κ' → R} (h : JointKer A B Z) : JointKer (rowAdd A i i' c) B Z :=
  ⟨h.1, fun y l => by rw [sum_rowAdd, h.2, h.2, mul_zero, mul_zero, zero_add]⟩

/-- The substitution matching a column addition. -/
def shear (j j' : κ) (c : R) (Z : κ × κ' → R) : κ × κ' → R :=
  fun p => Z p + delta p.1 j * (c * Z (j', p.2))

omit [Char2 R] [FinType κ'] in
theorem shear_isAdd (j j' : κ) (c : R) : IsAdd (shear (κ' := κ') j j' c) where
  map_add x y := funext fun p => by
    show x p + y p + delta p.1 j * (c * (x (j', p.2) + y (j', p.2))) = _
    rw [mul_add, mul_add, add_swap]; rfl
  map_zero := funext fun p => by
    show 0 + delta p.1 j * (c * 0) = 0
    rw [mul_zero, mul_zero, zero_add]

omit [FinType κ'] in
theorem shear_shear {j j' : κ} (h : j ≠ j') (c : R) (Z : κ × κ' → R) :
    shear j j' c (shear j j' c Z) = Z := funext fun p => by
  show Z p + _ + delta p.1 j * (c * (Z (j', p.2) + delta j' j * (c * Z (j', p.2)))) = Z p
  rw [delta_ne (Ne.symm h), zero_mul, add_zero, add_self_right]

omit [FinType ι] [FinType κ'] [Char2 R] in
theorem sum_shear (M : Matrix ι κ R) {j j' : κ} (c : R) (Z : κ × κ' → R)
    (i : ι) (l : κ') :
    sum (fun x => M i x * shear j j' c Z (x, l)) = sum fun x => colAdd M j j' c i x * Z (x, l) := by
  have h1 : sum (fun x => M i x * (delta x j * (c * Z (j', l)))) = M i j * (c * Z (j', l)) := by
    rw [sum_congr fun x => mul_left_comm (M i x) (delta x j) (c * Z (j', l)),
      sum_congr fun x => congrArg (· * _) (delta_comm (R := R) x j), sum_delta_mul]
  have h2 : sum (fun x => delta x j' * (c * M i j) * Z (x, l)) = c * M i j * Z (j', l) := by
    rw [sum_congr fun x => mul_assoc (delta x j') (c * M i j) (Z (x, l)),
      sum_congr fun x => congrArg (· * _) (delta_comm (R := R) x j'), sum_delta_mul]
  show sum (fun x => M i x * (Z (x, l) + delta x j * (c * Z (j', l)))) =
    sum fun x => (M i x + delta x j' * (c * M i j)) * Z (x, l)
  simp only [mul_add, add_mul, sum_add]
  rw [h1, h2]
  simp only [mul_assoc, mul_left_comm]

omit [FinType ι'] in
omit [FinType ι] in
theorem jointKer_shear {A : Matrix ι κ R} {B : Matrix ι' κ' R} {j j' : κ} (hj : j ≠ j') (c : R)
    {Z : κ × κ' → R} (h : JointKer A B Z) : JointKer (colAdd A j j' c) B (shear j j' c Z) := by
  refine ⟨fun x k => ?_, fun i l => ?_⟩
  · have e : sum (fun l => B k l * shear j j' c Z (x, l)) =
        sum (fun l => B k l * Z (x, l)) + delta x j * (c * sum fun l => B k l * Z (j', l)) := by
      show sum (fun l => B k l * (Z (x, l) + delta x j * (c * Z (j', l)))) = _
      simp only [mul_add, sum_add, mul_sum, mul_left_comm (B k _)]
    rw [e, h.1, h.1, mul_zero, mul_zero, zero_add]
  · rw [← sum_shear, shear_shear hj]
    exact h.2 i l

omit [FinType κ] [FinType ι] in
theorem colAdd_colAdd [FinType κ] (M : Matrix ι κ R) {j j' : κ} (h : j ≠ j') (c : R) :
    colAdd (colAdd M j j' c) j j' c = M := funext fun i => funext fun x => by
  show colAdd M j j' c i x + delta x j' * (c * colAdd M j j' c i j) = _
  rw [colAdd_ne M j j' c h]
  exact add_self_right _ _

omit [FinType ι'] in
/-- Elementary operations on the first matrix do not change the dimension. -/
theorem hasDim_reach {A A' : Matrix ι κ R} (hA : Reach A A') (B : Matrix ι' κ' R) {d : Nat} :
    HasDim (JointKer A' B) d → HasDim (JointKer A B) d := by
  induction hA with
  | refl => exact id
  | @row N i i' c hi _ ih =>
    refine fun h => ih (h.congr fun Z => ⟨fun h => ?_, jointKer_rowAdd c⟩)
    have := jointKer_rowAdd (i := i) (i' := i') c h
    rwa [rowAdd_rowAdd _ hi] at this
  | @col N j j' c hj _ ih =>
    refine fun h => ih (h.equiv (shear_isAdd j j' c) (shear_isAdd j j' c)
      (fun Z hZ => ⟨?_, shear_shear hj c Z⟩) fun Z hZ => ⟨jointKer_shear hj c hZ, shear_shear hj c Z⟩)
    have := jointKer_shear hj c hZ
    rwa [colAdd_colAdd _ hj] at this

omit [FinType ι] [FinType ι'] in
/-- Exchange the two factors. -/
theorem hasDim_jointKer_swap {A : Matrix ι κ R} {B : Matrix ι' κ' R} {d : Nat}
    (h : HasDim (JointKer A B) d) : HasDim (JointKer B A) d :=
  h.equiv (f := fun Z p => Z (p.2, p.1)) (g := fun Z p => Z (p.2, p.1)) ⟨fun _ _ => rfl, rfl⟩
    ⟨fun _ _ => rfl, rfl⟩ (fun _ hZ => ⟨⟨fun j k => hZ.2 k j, fun i l => hZ.1 l i⟩, rfl⟩)
    fun _ hZ => ⟨⟨fun j k => hZ.2 k j, fun i l => hZ.1 l i⟩, rfl⟩

theorem hasDim_reach_both {A A' : Matrix ι κ R} {B B' : Matrix ι' κ' R} (hA : Reach A A')
    (hB : Reach B B') {d : Nat} (h : HasDim (JointKer A' B') d) : HasDim (JointKer A B) d :=
  hasDim_reach hA B (hasDim_jointKer_swap (hasDim_reach hB A' (hasDim_jointKer_swap h)))

end Elementary

/-! ## Diagonal matrices -/

section Diagonal
variable {R : Type} [StarCommRing R]

/-- The diagonal matrix of a sequence. -/
def diag (n : Nat) (d : Nat → R) : Matrix (Fin n) (Fin n) R := fun i j => d i.val * delta i j

/-- The sum of `f` over `i < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) →
    sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, h n (Nat.lt_succ_self n), sumTo_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
    rw [sumTo, sumTo_add f g n, sumTo, sumTo]
    simp only [Nat.add_assoc, Nat.add_left_comm]

theorem mulVec_diag (n : Nat) (d : Nat → R) (x : Fin n → R) (i : Fin n) :
    sum (fun j => diag n d i j * x j) = d i.val * x i := by
  show sum (fun j => d i.val * delta i j * x j) = _
  rw [sum_congr fun j => mul_assoc (d i.val) (delta i j) (x j), ← mul_sum, sum_delta_mul]

/-- A product over an index range splits off its last coordinate. -/
theorem hasDim_pi {V : Type} [AddMon V] [Char2 V] : ∀ (n : Nat) (S : Nat → V → Prop) (d : Nat → Nat),
    (∀ i, HasDim (S i) (d i)) →
    HasDim (fun x : Fin n → V => ∀ i, S i.val (x i)) (sumTo d n)
  | 0, _, _, _ => hasDim_zero.congr fun x => ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, S, d, h => by
    refine ((hasDim_pi n S d h).prod (h n)).equiv
      (f := fun p i => if hi : i.val < n then p.1 ⟨i.val, hi⟩ else p.2)
      (g := fun x => (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, x (Fin.last n)))
      (IsAdd.of_add fun p q => funext fun i => ?_) ⟨fun _ _ => rfl, rfl⟩ (fun p hp => ⟨fun i => ?_, ?_⟩)
      fun x hx => ⟨⟨fun i => hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hx (Fin.last n)⟩, funext fun i => ?_⟩
    · show (if hi : i.val < n then (p + q).1 ⟨i.val, hi⟩ else (p + q).2) =
        (if hi : i.val < n then p.1 ⟨i.val, hi⟩ else p.2) +
          if hi : i.val < n then q.1 ⟨i.val, hi⟩ else q.2
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]; rfl
      · simp only [hi, ↓reduceDIte]; rfl
    · by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]; exact hp.1 ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        rw [Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)]; exact hp.2
    · refine Prod.ext (funext fun i => ?_) ?_
      · simp only [i.isLt, ↓reduceDIte]
      · simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        exact congrArg x (Fin.ext
          (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt)))

/-- The two-sided kernel of two diagonal matrices splits into one space for each pair. -/
theorem hasDim_jointKer_diag [Char2 R] (m n : Nat) (d e : Nat → R) (g : Nat → Nat → Nat)
    (h : ∀ i j, HasDim (fun z : R => d i * z = 0 ∧ e j * z = 0) (g i j)) :
    HasDim (JointKer (diag m d) (diag n e)) (sumTo (fun i => sumTo (g i) n) m) := by
  have h1 := hasDim_pi m (fun i (x : Fin n → R) => ∀ j : Fin n, d i * x j = 0 ∧ e j.val * x j = 0)
    (fun i => sumTo (g i) n) fun i => hasDim_pi n (fun j z => d i * z = 0 ∧ e j * z = 0) (g i) (h i)
  refine h1.equiv (f := fun x p => x p.1 p.2) (g := fun Z i j => Z (i, j)) ⟨fun _ _ => rfl, rfl⟩
    ⟨fun _ _ => rfl, rfl⟩ (fun x hx => ⟨⟨fun j k => ?_, fun i l => ?_⟩, rfl⟩)
    fun Z hZ => ⟨fun i j => ⟨?_, ?_⟩, rfl⟩
  · rw [mulVec_diag n e (fun l => x j l)]; exact (hx j k).2
  · rw [mulVec_diag m d (fun j => x j l)]; exact (hx i l).1
  · exact (mulVec_diag m d (fun x => Z (x, j)) i).symm.trans (hZ.2 i j)
  · exact (mulVec_diag n e (fun x => Z (i, x)) j).symm.trans (hZ.1 i j)

end Diagonal

/-! ## Reduction to diagonal form -/

section Reduction
variable {n : Nat}

/-- Swap two rows with three additions. -/
theorem reach_swap_row {m k : Nat} (M : Matrix (Fin m) (Fin k) Poly) {i i' : Fin m} (h : i ≠ i') :
    ∃ N, Reach M N ∧ ∀ j, N i j = M i' j := by
  refine ⟨_, ((Reach.row i' i 1 (Ne.symm h) (.refl M)).row i i' 1 h).row i' i 1 (Ne.symm h),
    fun j => ?_⟩
  simp only [rowAdd_eq, rowAdd_ne _ _ _ _ h, rowAdd_ne _ _ _ _ (Ne.symm h), one_mul]
  xor_ring

theorem reach_swap_col {m k : Nat} (M : Matrix (Fin m) (Fin k) Poly) {j j' : Fin k} (h : j ≠ j') :
    ∃ N, Reach M N ∧ ∀ i, N i j = M i j' := by
  refine ⟨_, ((Reach.col j' j 1 (Ne.symm h) (.refl M)).col j j' 1 h).col j' j 1 (Ne.symm h),
    fun i => ?_⟩
  simp only [colAdd_eq, colAdd_ne _ _ _ _ h, colAdd_ne _ _ _ _ (Ne.symm h), one_mul]
  xor_ring

/-- Either every entry of a list satisfies a decidable property or one fails it. -/
theorem all_or_exists {α : Type} (p : α → Prop) [DecidablePred p] : ∀ l : List α,
    (∀ x, x ∈ l → p x) ∨ ∃ x, x ∈ l ∧ ¬p x
  | [] => Or.inl fun _ h => absurd h List.not_mem_nil
  | a :: l => by
    by_cases ha : p a
    · rcases all_or_exists p l with h | ⟨x, hx, hp⟩
      · exact Or.inl fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (h x)
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hp⟩
    · exact Or.inr ⟨a, List.mem_cons_self, ha⟩

theorem all_or_exists_fin {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    (∀ x, p x) ∨ ∃ x, ¬p x :=
  (all_or_exists p (finList m)).imp (fun h x => h x (mem_finList x)) fun ⟨x, _, h⟩ => ⟨x, h⟩

/-- Reduce row zero modulo the pivot, for the columns in a list. -/
theorem clear_row {m k : Nat} : ∀ (l : List (Fin k)) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    l.Nodup → (∀ j : Fin k, M 0 0 ∣ M 0 j.succ) → ∃ N, Reach M N ∧ (∀ i, N i 0 = M i 0) ∧
      (∀ j, j ∈ l → N 0 j.succ = 0) ∧ ∀ j : Fin k, M 0 0 ∣ N 0 j.succ
  | [], M, _, h => ⟨M, .refl M, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | j :: l, M, hn, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨N, hr, h0, hl, hd⟩ := clear_row l M hn.2 h
    obtain ⟨c, hc⟩ := hd j
    have hj : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    refine ⟨_, hr.col 0 j.succ c hj, fun i => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [colAdd_ne _ _ _ _ hj, h0]
    · by_cases e : x = j
      · rw [e, colAdd_eq, h0, hc, mul_comm, add_self]
      · rw [colAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]
        exact hl x ((List.mem_cons.mp hx).resolve_left e)
    · by_cases e : x = j
      · rw [e, colAdd_eq, h0, hc, mul_comm, add_self]; exact dvd_zero _
      · rw [colAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]; exact hd x

/-- Clear column zero, when row zero is already clear. -/
theorem clear_col {m k : Nat} : ∀ (l : List (Fin m)) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    l.Nodup → (∀ j : Fin k, M 0 j.succ = 0) → (∀ i : Fin m, M 0 0 ∣ M i.succ 0) →
    ∃ N, Reach M N ∧ (∀ j, N 0 j = M 0 j) ∧ (∀ i, i ∈ l → N i.succ 0 = 0) ∧
      ∀ i : Fin m, M 0 0 ∣ N i.succ 0
  | [], M, _, _, h => ⟨M, .refl M, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | i :: l, M, hn, hz, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨N, hr, h0, hl, hd⟩ := clear_col l M hn.2 hz h
    obtain ⟨c, hc⟩ := hd i
    have hi : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    refine ⟨_, hr.row 0 i.succ c hi, fun j => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [rowAdd_ne _ _ _ _ hi, h0]
    · by_cases e : x = i
      · rw [e, rowAdd_eq, h0, hc, mul_comm, add_self]
      · rw [rowAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]
        exact hl x ((List.mem_cons.mp hx).resolve_left e)
    · by_cases e : x = i
      · rw [e, rowAdd_eq, h0, hc, mul_comm, add_self]; exact dvd_zero _
      · rw [rowAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]; exact hd x

/-- A matrix whose first row and column vanish away from the corner. -/
def Cleared {m k : Nat} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly) : Prop :=
  (∀ j : Fin k, M 0 j.succ = 0) ∧ ∀ i : Fin m, M i.succ 0 = 0

/-- With a nonzero corner, Euclid's algorithm clears the first row and column. -/
theorem clear_pivot {m k : Nat} : ∀ (s : Nat) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    M 0 0 ≠ 0 → size (M 0 0) ≤ s → ∃ N, Reach M N ∧ Cleared N
  | 0, M, h, hs => absurd (size_eq_zero (Nat.le_antisymm hs (Nat.zero_le _))) h
  | s + 1, M, h, hs => by
    have descend : ∀ N : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly, Reach M N → N 0 0 ≠ 0 →
        size (N 0 0) < size (M 0 0) → ∃ N, Reach M N ∧ Cleared N := fun N hr h0 hlt => by
      obtain ⟨P, hP, hc⟩ := clear_pivot s N h0 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hs))
      exact ⟨P, hr.trans hP, hc⟩
    have hrem : ∀ p : Poly, p + quo p (M 0 0) * M 0 0 = rem p (M 0 0) := fun p => by
      refine (congrArg (· + quo p (M 0 0) * M 0 0) (quo_rem p h).1).trans ?_
      show quo p _ * _ + rem p _ + quo p _ * _ = _
      rw [add_comm (quo p _ * _), add_self_right]
    rcases all_or_exists_fin fun j : Fin k => rem (M 0 j.succ) (M 0 0) = 0 with hrow | ⟨j, hj⟩
    · rcases all_or_exists_fin fun i : Fin m => rem (M i.succ 0) (M 0 0) = 0 with hcol | ⟨i, hi⟩
      · obtain ⟨N, hN, h0, hz, _⟩ := clear_row (finList k) M (finList_nodup k)
          fun j => (rem_eq_zero_iff h).mp (hrow j)
        obtain ⟨P, hP, hP0, hPz, _⟩ := clear_col (finList m) N (finList_nodup m)
          (fun j => hz j (mem_finList j)) fun i => by
            rw [h0, h0]; exact (rem_eq_zero_iff h).mp (hcol i)
        exact ⟨P, hN.trans hP, fun j => by rw [hP0]; exact hz j (mem_finList j),
          fun i => hPz i (mem_finList i)⟩
      · have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        obtain ⟨P, hP, hsw⟩ := reach_swap_row (rowAdd M 0 i.succ (quo (M i.succ 0) (M 0 0))) hne
        have e : P 0 0 = rem (M i.succ 0) (M 0 0) := by rw [hsw, rowAdd_eq, hrem]
        refine descend P (Reach.trans (.row 0 i.succ _ hne (.refl M)) hP) (by rw [e]; exact hi) ?_
        rw [e]; exact (quo_rem _ h).2
    · have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      obtain ⟨P, hP, hsw⟩ := reach_swap_col (colAdd M 0 j.succ (quo (M 0 j.succ) (M 0 0))) hne
      have e : P 0 0 = rem (M 0 j.succ) (M 0 0) := by rw [hsw, colAdd_eq, hrem]
      refine descend P (Reach.trans (.col 0 j.succ _ hne (.refl M)) hP) (by rw [e]; exact hj) ?_
      rw [e]; exact (quo_rem _ h).2

theorem clear_corner {m k : Nat} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly) :
    ∃ N, Reach M N ∧ Cleared N := by
  by_cases h : M 0 0 = 0
  · rcases all_or_exists_fin fun j : Fin k => M 0 j.succ = 0 with hrow | ⟨j, hj⟩
    · rcases all_or_exists_fin fun i : Fin m => M i.succ 0 = 0 with hcol | ⟨i, hi⟩
      · exact ⟨M, .refl M, hrow, hcol⟩
      · obtain ⟨P, hP, hsw⟩ := reach_swap_row M (Fin.succ_ne_zero i).symm
        obtain ⟨N, hN, hc⟩ := clear_pivot _ P (by rw [hsw]; exact hi) (Nat.le_refl _)
        exact ⟨N, hP.trans hN, hc⟩
    · obtain ⟨P, hP, hsw⟩ := reach_swap_col M (Fin.succ_ne_zero j).symm
      obtain ⟨N, hN, hc⟩ := clear_pivot _ P (by rw [hsw]; exact hj) (Nat.le_refl _)
      exact ⟨N, hP.trans hN, hc⟩
  · exact clear_pivot _ M h (Nat.le_refl _)

/-- A corner entry joined to a smaller matrix. -/
def corner {m k : Nat} (p : Poly) (M : Matrix (Fin m) (Fin k) Poly) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) Poly
  | ⟨0, _⟩, ⟨0, _⟩ => p
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
  | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ => M ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem delta_succ {m : Nat} (i j : Fin m) : (delta i.succ j.succ : Poly) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, delta_self]
  · rw [delta_ne h, delta_ne fun e => h (Fin.succ_inj.mp e)]

theorem reach_corner {m k : Nat} (p : Poly) {M N : Matrix (Fin m) (Fin k) Poly} (h : Reach M N) :
    Reach (corner p M) (corner p N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : corner p (rowAdd N i i' c) = rowAdd (corner p N) i.succ i'.succ c := by
      refine funext fun x => funext fun y => ?_
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (rowAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero i').symm 0).symm
      | ⟨0, _⟩, ⟨y + 1, hy⟩ =>
        exact (rowAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero i').symm ⟨y + 1, hy⟩).symm
      | ⟨x + 1, hx⟩, ⟨0, _⟩ =>
        show 0 = 0 + _ * (c * 0)
        rw [mul_zero, mul_zero, add_zero]
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ =>
        exact congrArg (N _ _ + · * (c * N i _))
          (delta_succ ⟨x, Nat.lt_of_succ_lt_succ hx⟩ i').symm
    rw [e]; exact .row _ _ c (fun e => hi (Fin.succ_inj.mp e)) ih
  | @col N j j' c hj _ ih =>
    have e : corner p (colAdd N j j' c) = colAdd (corner p N) j.succ j'.succ c := by
      refine funext fun x => funext fun y => ?_
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (colAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero j').symm 0).symm
      | ⟨x + 1, hx⟩, ⟨0, _⟩ =>
        exact (colAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero j').symm ⟨x + 1, hx⟩).symm
      | ⟨0, _⟩, ⟨y + 1, hy⟩ =>
        show 0 = 0 + _ * (c * 0)
        rw [mul_zero, mul_zero, add_zero]
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ =>
        exact congrArg (N _ _ + · * (c * N _ j))
          (delta_succ ⟨y, Nat.lt_of_succ_lt_succ hy⟩ j').symm
    rw [e]; exact .col _ _ c (fun e => hj (Fin.succ_inj.mp e)) ih

/-- **Diagonal form.** Row and column additions diagonalise every square matrix of polynomials. -/
theorem exists_diagonal : ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) Poly),
    ∃ d : Nat → Poly, Reach M (diag n d)
  | 0, M => ⟨fun _ => 0, by
      rw [show diag 0 (fun _ => 0) = M from funext fun i => i.elim0]; exact .refl M⟩
  | n + 1, M => by
    obtain ⟨N, hN, hrow, hcol⟩ := clear_corner M
    obtain ⟨d, hd⟩ := exists_diagonal n fun i j => N i.succ j.succ
    refine ⟨fun | 0 => N 0 0 | i + 1 => d i, ?_⟩
    have e1 : N = corner (N 0 0) fun i j => N i.succ j.succ := funext fun x => funext fun y =>
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨y + 1, hy⟩ => hrow ⟨y, Nat.lt_of_succ_lt_succ hy⟩
      | ⟨x + 1, hx⟩, ⟨0, _⟩ => hcol ⟨x, Nat.lt_of_succ_lt_succ hx⟩
      | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => rfl
    have e2 : corner (N 0 0) (diag n d) = diag (n + 1) fun | 0 => N 0 0 | i + 1 => d i :=
      funext fun x => funext fun y => match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => (mul_one (N 0 0)).symm
      | ⟨0, _⟩, ⟨y + 1, _⟩ => (mul_zero (N 0 0)).symm
      | ⟨x + 1, _⟩, ⟨0, _⟩ => (mul_zero (d x)).symm
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ => congrArg (d x * ·)
          (delta_succ ⟨x, Nat.lt_of_succ_lt_succ hx⟩ ⟨y, Nat.lt_of_succ_lt_succ hy⟩).symm
    rw [← e2]
    refine hN.trans ?_
    rw [e1]
    exact reach_corner _ hd

end Reduction

/-! ## The dimension for arbitrary square base matrices -/

section General
variable {L : Nat} (hL : 0 < L)

/-- The matrix of classes modulo `t ^ L - 1`. -/
def reduce (L : Nat) {ι κ : Type} (M : Matrix ι κ Poly) : Matrix ι κ (Cyc L) :=
  fun i j => ofPoly L (M i j)

include hL

theorem ofPoly_delta {ι : Type} [FinType ι] (i j : ι) : ofPoly L (delta i j) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, delta_self, ofPoly_one hL]
  · rw [delta_ne h, delta_ne h]; exact (ofPoly_isAdd hL).map_zero

theorem Reach.reduce {ι κ : Type} [FinType ι] [FinType κ] {M N : Matrix ι κ Poly}
    (h : Reach M N) : Reach (QldpcKunneth.reduce L M) (QldpcKunneth.reduce L N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : QldpcKunneth.reduce L (rowAdd N i i' c) =
        rowAdd (QldpcKunneth.reduce L N) i i' (ofPoly L c) := funext fun x => funext fun j => by
      show ofPoly L (N x j + delta x i' * (c * N i j)) = _
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_delta hL]; rfl
    rw [e]; exact .row i i' _ hi ih
  | @col N j j' c hj _ ih =>
    have e : QldpcKunneth.reduce L (colAdd N j j' c) =
        colAdd (QldpcKunneth.reduce L N) j j' (ofPoly L c) := funext fun i => funext fun x => by
      show ofPoly L (N i x + delta x j' * (c * N i j)) = _
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_delta hL]; rfl
    rw [e]; exact .col j j' _ hj ih

theorem reduce_diag (n : Nat) (d : Nat → Poly) :
    reduce L (diag n d) = diag n fun i => ofPoly L (d i) := funext fun i => funext fun j => by
  show ofPoly L (d i.val * delta i j) = _
  rw [ofPoly_mul hL, ofPoly_delta hL]; rfl

omit hL in
theorem adjoint_diag {R : Type} [StarCommRing R] (n : Nat) (d : Nat → R) :
    adjoint (diag n d) = diag n fun i => star (d i) := funext fun i => funext fun j => by
  show star (d j.val * delta j i) = star (d i.val) * delta i j
  rw [star_mul, star_delta]
  by_cases h : i = j
  · rw [h]
  · rw [delta_ne h, delta_ne (Ne.symm h), mul_zero, mul_zero]

/-- **Lifted products of arbitrary square base matrices.** For matrices `A` and `B` of polynomials,
of sizes `m` and `n`, let `d` and `e` be the entries of any diagonal forms reached by row and column
additions. The logical dimension is twice the sum of `deg gcd(d i, e j, t ^ L - 1)`. -/
theorem lifted_product_dimension_diagonal {m n : Nat} {A : Matrix (Fin m) (Fin m) Poly}
    {B : Matrix (Fin n) (Fin n) Poly} {d e : Nat → Poly} (hA : Reach A (diag m d))
    (hB : Reach B (diag n e)) :
    logicalQubits (expand (lpX (reduce L A) (reduce L B))) (expand (lpZ (reduce L A) (reduce L B))) =
      2 * sumTo (fun i => sumTo (fun j => deg (gcd (gcd (d i) (e j)) (modulus L))) n) m := by
  have hA1 := hA.reduce hL
  have hB1 := hB.reduce hL
  rw [reduce_diag hL] at hA1 hB1
  have hA2 := hA1.adjoint
  have hB2 := hB1.adjoint
  rw [adjoint_diag] at hA2 hB2
  have h := lifted_product_dimension (reduce L A) (reduce L B)
    (hasDim_reach_both hA2 hB2 (hasDim_jointKer_diag m n _ _
      (fun i j => deg (common L (d i) (e j))) fun i j => hasDim_star_annihilator hL (d i) (e j)))
    (hasDim_reach_both hA1 hB1 (hasDim_jointKer_diag m n _ _
      (fun i j => deg (common L (d i) (e j))) fun i j => hasDim_annihilator hL (d i) (e j)))
  simp only [← Nat.two_mul] at h
  rw [Nat.add_comm (_ * L)] at h
  exact Nat.add_right_cancel h

/-- The kernel dimension of the binary expansion of one factor, from the same diagonal form. -/
theorem kernel_dimension_diagonal {n : Nat} {A : Matrix (Fin n) (Fin n) Poly} {d : Nat → Poly}
    (hA : Reach A (diag n d)) :
    HasDim (Ker (expand (reduce L A))) (sumTo (fun i => deg (gcd (d i) (modulus L))) n) := by
  have hA1 := hA.reduce hL
  rw [reduce_diag hL] at hA1
  have h0 : ∀ z : Cyc L, (0 : Cyc L) * z = 0 := zero_mul
  have h := hasDim_reach hA1 (diag 1 fun _ => (0 : Cyc L)) (hasDim_jointKer_diag n 1 _ _
    (fun i _ => deg (common L (d i) (d i))) fun i j =>
      (hasDim_annihilator hL (d i) (d i)).congr fun z => ⟨fun h => ⟨h.1, h0 z⟩, fun h => ⟨h.1, h.1⟩⟩)
  have e : sumTo (fun i => sumTo (fun _ => deg (common L (d i) (d i))) 1) n =
      sumTo (fun i => deg (gcd (d i) (modulus L))) n := sumTo_congr fun i _ => by
    show 0 + _ = _
    rw [Nat.zero_add, common_self]
  rw [e] at h
  refine hasDim_ker_expand (h.equiv (f := fun Z j => Z (j, 0)) (g := fun x p => x p.1)
    (T := fun x => mulVec (reduce L A) x = 0) ⟨fun _ _ => rfl, rfl⟩ ⟨fun _ _ => rfl, rfl⟩
    (fun Z hZ => ⟨funext fun i => hZ.2 i 0, funext fun p => ?_⟩)
    fun x hx => ⟨⟨fun j k => ?_, fun i _ => congrFun hx i⟩, rfl⟩) fun _ => Iff.rfl
  · exact congrArg (fun l => Z (p.1, l)) (Fin.ext (Nat.lt_one_iff.mp p.2.isLt).symm)
  · rw [mulVec_diag 1 (fun _ => (0 : Cyc L)) (fun _ => x j)]; exact zero_mul _

/-- The unconditional form: diagonal forms exist for every pair of square matrices. -/
theorem lifted_product_dimension_exists {m n : Nat} (A : Matrix (Fin m) (Fin m) Poly)
    (B : Matrix (Fin n) (Fin n) Poly) :
    ∃ d e : Nat → Poly, Reach A (diag m d) ∧ Reach B (diag n e) ∧
      logicalQubits (expand (lpX (reduce L A) (reduce L B)))
        (expand (lpZ (reduce L A) (reduce L B))) =
      2 * sumTo (fun i => sumTo (fun j => deg (gcd (gcd (d i) (e j)) (modulus L))) n) m := by
  obtain ⟨d, hd⟩ := exists_diagonal m A
  obtain ⟨e, he⟩ := exists_diagonal n B
  exact ⟨d, e, hd, he, lifted_product_dimension_diagonal hL hd he⟩

end General

end QldpcKunneth




/-!
# Concrete codes

Every number here is evaluated by the kernel. The first group uses polynomials at `L = 127` and
smaller lengths, and shows where the law `k = 2K` stops. The second group is the study's square
hypergraph products and the lifted products that share their factor. The third group is the study's
rectangular code at `L = 127`.
-/

namespace QldpcKunneth
open Poly Cyc

/-- The sum of `t ^ e` over a list of exponents. -/
def poly : List Nat → Poly
  | [] => 0
  | e :: l => X e + poly l

/-! ## Two-block cyclic codes -/

/-- At `L = 127` a two-block code of 254 qubits with ten ones in each row has 28 logical qubits. -/
theorem bicycle_127 :
    2 * 127 - rank (bicycleX 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) -
      rank (bicycleZ 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 28 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

theorem bicycle_127_ranks :
    rank (bicycleX 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 113 ∧
      rank (bicycleZ 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 113 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

/-- At `L = 63` a two-block code of 126 qubits has 28 logical qubits. -/
theorem bicycle_63 :
    2 * 63 - rank (bicycleX 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) -
      rank (bicycleZ 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 28 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

theorem bicycle_63_ranks :
    rank (bicycleX 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 49 ∧
      rank (bicycleZ 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 49 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

theorem bicycle_12_ranks : rank (bicycleX 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 10 ∧
    rank (bicycleZ 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 10 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

/-- An even length, where `t ^ 12 - 1` has repeated factors and the common divisor is the square
`(t + 1) ^ 2`. -/
theorem bicycle_even :
    gcd (gcd (poly [0, 1, 2, 3]) (poly [0, 2])) (modulus 12) = poly [0, 1] * poly [0, 1] ∧
      2 * 12 - rank (bicycleX 12 (poly [0, 1, 2, 3]) (poly [0, 2])) -
        rank (bicycleZ 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 4 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

/-! ## Where the law `k = 2K` stops -/

/-- Equal kernel dimensions are not enough. At `L = 7` the circulant matrices of `1 + t + t³` and
`1 + t² + t³` both have kernels of dimension three, and their two-block code has no logical
qubits. -/
theorem equal_kernels_zero_logical :
    HasDim (Ker (circ 7 (poly [0, 1, 3]))) 3 ∧ HasDim (Ker (circ 7 (poly [0, 2, 3]))) 3 ∧
      2 * 7 - rank (bicycleX 7 (poly [0, 1, 3]) (poly [0, 2, 3])) -
        rank (bicycleZ 7 (poly [0, 1, 3]) (poly [0, 2, 3])) = 0 := by
  have h1 := hasDim_ker_circ (L := 7) (by decide) (poly [0, 1, 3])
  have h2 := hasDim_ker_circ (L := 7) (by decide) (poly [0, 2, 3])
  rw [show deg (gcd (poly [0, 1, 3]) (modulus 7)) = 3 by decide +kernel] at h1
  rw [show deg (gcd (poly [0, 2, 3]) (modulus 7)) = 3 by decide +kernel] at h2
  refine ⟨h1, h2, ?_⟩
  rw [bicycle_dimension (by decide)]; decide +kernel

/-- One matrix used twice is not enough either. The two by two diagonal matrix with both entries
`1 + t` at `L = 3` has a kernel of dimension two, and its lifted product with itself has eight
logical qubits. -/
theorem diagonal_eight_logical :
    HasDim (Ker (expand (reduce 3 (diag 2 fun _ => poly [0, 1])))) 2 ∧
      logicalQubits
        (expand (lpX (reduce 3 (diag 2 fun _ => poly [0, 1])) (reduce 3 (diag 2 fun _ => poly [0, 1]))))
        (expand (lpZ (reduce 3 (diag 2 fun _ => poly [0, 1])) (reduce 3 (diag 2 fun _ => poly [0, 1]))))
        = 8 := by
  refine ⟨?_, (lifted_product_dimension_diagonal (by decide) (.refl _) (.refl _)).trans
    (by decide +kernel)⟩
  have h := kernel_dimension_diagonal (L := 3) (by decide) (n := 2) (.refl (diag 2 fun _ => poly [0, 1]))
  rwa [show sumTo (fun _ => deg (gcd (poly [0, 1]) (modulus 3))) 2 = 2 by decide +kernel] at h

/-! ## The products of the study

The factor has 20 layers of 41 bits. Layer `i` carries `t ^ a + t ^ (-a)` with `a = 13 ^ i` modulo
41, plus one in the weight-eight case. -/

/-- The diagonal entries, without and with the added identity. -/
def factorEntry (e : Bool) (i : Nat) : Poly :=
  poly [13 ^ i % 41, 41 - 13 ^ i % 41] + cons e 0

/-- The factor over the cyclic ring. -/
def factorRing (e : Bool) : Matrix (Fin 20) (Fin 20) (Cyc 41) := layer 41 19 (factorEntry e)

/-- The binary factor with 820 rows and 820 columns. -/
def factor (e : Bool) : Matrix (Fin 20 × Fin 41) (Fin 20 × Fin 41) Bool := expand (factorRing e)

theorem factor_degree : ∀ e : Bool,
    deg (gcd (layeredDet 19 (factorEntry e)) (modulus 41)) = if e then 41 else 40 := by
  decide +kernel

theorem factor_kernel (e : Bool) : HasDim (Ker (factor e)) (if e then 41 else 40) := by
  rw [← factor_degree]
  exact hasDim_ker_factor (by decide) (cyclicPair_layer (by decide) 19 (factorEntry e))

theorem product_qubits (e : Bool) :
    card ((Fin 20 × Fin 41) × (Fin 20 × Fin 41) ⊕ (Fin 20 × Fin 41) × (Fin 20 × Fin 41)) =
      1344800 ∧
    mulMat (lpX (factor e) (transpose (factor e)))
      (transpose (lpZ (factor e) (transpose (factor e)))) = 0 := by
  refine ⟨?_, hypergraph_product_orthogonal _ _⟩
  rw [card_sum, card_prod, card_prod, card_fin, card_fin]

/-- The weight-six product has 3200 logical qubits. -/
theorem product_six : logicalQubits (lpX (factor false) (transpose (factor false)))
    (lpZ (factor false) (transpose (factor false))) = 3200 :=
  hypergraph_product_square (factor_kernel false)

/-- The weight-eight product has 3362 logical qubits. -/
theorem product_eight : logicalQubits (lpX (factor true) (transpose (factor true)))
    (lpZ (factor true) (transpose (factor true))) = 3362 :=
  hypergraph_product_square (factor_kernel true)

/-- The ranks of the check matrices of both products. -/
theorem product_ranks : ∀ e : Bool,
    rank (lpX (factor e) (transpose (factor e))) = (if e then 670719 else 670800) ∧
      rank (lpZ (factor e) (transpose (factor e))) = if e then 670719 else 670800 := by
  intro e
  have h := hypergraph_product_square_ranks (factor_kernel e)
  rw [card_prod, card_fin, card_fin] at h
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have key : 20 * 41 * (20 * 41) = 40 * 40 + 670800 := by decide
    exact ⟨Nat.add_left_cancel (h.1.trans key), Nat.add_left_cancel (h.2.trans key)⟩
  · simp only [↓reduceIte] at h ⊢
    have key : 20 * 41 * (20 * 41) = 41 * 41 + 670719 := by decide
    exact ⟨Nat.add_left_cancel (h.1.trans key), Nat.add_left_cancel (h.2.trans key)⟩

/-- The lifted products of the same factor, with 32800 qubits, have `2 * 40` and `2 * 41` logical
qubits. -/
theorem lifted_factor (e : Bool) :
    logicalQubits (expand (lpX (factorRing e) (transpose (factorRing e))))
      (expand (lpZ (factorRing e) (transpose (factorRing e)))) = if e then 82 else 80 := by
  have h := cyclicPair_layer (L := 41) (by decide) 19 (factorEntry e)
  have h' := cyclicPair_transpose_layer (L := 41) (by decide) 19 (factorEntry e)
  refine (lifted_product_dimension_cyclic (by decide) h h').trans ?_
  rw [common_self, factor_degree]
  cases e <;> rfl

theorem eq_of_add_eq {a r n k : Nat} (h : a + r = n) (key : n = a + k) : r = k :=
  Nat.add_left_cancel (h.trans key)

/-- The ranks of the check matrices of both lifted products. -/
theorem lifted_factor_ranks : ∀ e : Bool,
    rank (expand (lpX (factorRing e) (transpose (factorRing e)))) = (if e then 16359 else 16360) ∧
      rank (expand (lpZ (factorRing e) (transpose (factorRing e)))) =
        if e then 16359 else 16360 := by
  intro e
  have h := lifted_product_ranks_cyclic (by decide)
    (cyclicPair_layer (L := 41) (by decide) 19 (factorEntry e))
    (cyclicPair_transpose_layer (L := 41) (by decide) 19 (factorEntry e))
  rw [common_self, factor_degree, card_fin] at h
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨eq_of_add_eq h.1 (by decide +kernel), eq_of_add_eq h.2 (by decide +kernel)⟩
  · simp only [↓reduceIte] at h ⊢
    exact ⟨eq_of_add_eq h.1 (by decide +kernel), eq_of_add_eq h.2 (by decide +kernel)⟩

/-! ## The rectangular code at `L = 127` -/

section Rectangle
variable {L : Nat} {ι κ : Type} [FinType ι] [FinType κ]

/-- A matrix over the ring with a right inverse has full row rank after expansion. -/
theorem rank_of_right_inverse {M : Matrix ι κ (Cyc L)} {N : Matrix κ ι (Cyc L)}
    (h : mulMat M N = delta) : rank (expand M) = card ι * L := by
  refine (rank_eq_of_im (HasDim.congr hasDim_univ fun y => ⟨fun _ => ?_, fun _ => trivial⟩)).trans
    (by rw [card_prod, card_fin])
  refine ⟨join (mulVec N (blocks y)), ?_⟩
  rw [mulVec_expand, show blocks (join (mulVec N (blocks y))) = mulVec N (blocks y) from rfl,
    mulVec_mulVec, h]
  exact funext fun p => congrFun (sum_delta_mul p.1 (blocks y)) p.2

end Rectangle

/-- Look up an entry of a table of shifts. -/
def entry (t : List (List (Option Nat))) (i j : Nat) : Option Nat := (t.getD i []).getD j none

/-- The polynomial of a shift `s`: its circulant matrix has a one in column `r + s` of row `r`. -/
def shiftPoly (L : Nat) : Option Nat → Poly
  | none => 0
  | some s => X (L - s)

/-- The four by ten matrix of a table. -/
def shiftMatrix (t : List (List (Option Nat))) : Matrix (Fin 4) (Fin 10) (Cyc 127) :=
  fun i j => ofPoly 127 (shiftPoly 127 (entry t i.val j.val))

/-- The shifts of the X checks. -/
def shiftsX : List (List (Option Nat)) :=
  [[none, none, some 87, some 80, some 116, some 121, some 46, some 109, some 115, some 3],
   [some 106, some 43, none, none, some 51, some 57, some 5, some 69, some 92, some 107],
   [some 15, some 84, some 115, some 11, none, none, some 102, some 56, some 101, some 104],
   [some 121, some 104, some 49, some 40, some 70, some 115, none, none, some 21, some 78]]

/-- The shifts of the Z checks. -/
def shiftsZ : List (List (Option Nat)) :=
  [[none, none, some 110, some 103, some 4, some 9, some 85, some 21, some 84, some 99],
   [some 38, some 102, none, none, some 68, some 74, some 125, some 62, some 107, some 122],
   [some 124, some 66, some 52, some 75, none, none, some 11, some 92, some 110, some 113],
   [some 104, some 87, some 23, some 14, some 10, some 55, none, none, some 9, some 66]]

/-- The polynomial whose coefficients are the lowest `n` binary digits of `x`. -/
def ofBits : Nat → Nat → Poly
  | 0, _ => 0
  | n + 1, x => cons (x % 2 == 1) (ofBits n (x / 2))

/-- Right inverse of the X checks, one binary number per entry. -/
def inverseX : List (List Nat) :=
  [[0x5e16e6d2f08ef5419c2dddcc2f1551e,
    0x67304dc805400667bb8ede91d563764c,
    0x2b2c99182a37616408f93c6cb753e09f,
    0x670c15dad076075fb034f15ee8092780],
   [0x1942dddcc2f1551e0bc2dc9a5e11dea8,
    0x3b0ede91d563764cce6093d00a800ccf,
    0x8f93c6cb753e09f56593270546ec2c8,
    0x30b4f15ee8092780ce182bb5a0ec0ebf],
   [0x483ab30a99266fd2a88cba9d832ba432,
    0x6f1605b13d61e63c58c75261a9c86d2d,
    0x370e03c21287b53526c599318cc8fd3c,
    0xe6588c2bf188d9a22d4dac13d79b187],
   [0x329075661d334cdfa55119713b065748,
    0x2dde2c0b6a7ac3cc78b18ea0c35390da,
    0x3c6e1c0784250f6a6a4d8b36631991fa,
    0x71ccb118d7e311b3445a9b5827af363],
   [0x1,
    0x1,
    0x0,
    0x1],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x1,
    0x1,
    0x1,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0]]

/-- Right inverse of the Z checks. -/
def inverseZ : List (List Nat) :=
  [[0x28cfa846be9b382f9152614ff0177f8b,
    0x3b1ecdc6da10a101b5fb2a86e69a549a,
    0x72a2ba6b4168d2a08c73d518c4daf856,
    0x711ffc3c1ef807ac38765ed833eb86fa],
   [0x1152604ff0177f8b519f50897d36705f,
    0x35fb2bc6e69a549a763d9b89b4214203,
    0xc73d418c4daf856e54574d682d1a541,
    0x38765ed833eb86fae23ff87c3df00f58],
   [0x4b6bb9500b683ea21625715d5c0eaa94,
    0x2f137027502507de5fc6db42d7e7ad2f,
    0x3e022d1b2409ca7b5a1e1c42d063129f,
    0x303160a0d7bca8ee386834bb3c4edd2b],
   [0x1496d7faa016d07d442c4ae2babc1d55,
    0x2f5e26e84ea04a0fbcbf8db685abcf5a,
    0x1f7c045a36481394f6b43c3885a4c625,
    0x2b6062c941af7951dc70d06976789dba],
   [0x1,
    0x1,
    0x0,
    0x1],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x1,
    0x1,
    0x1,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0]]

/-- The ten by four matrix of a table of binary numbers. -/
def bitsMatrix (t : List (List Nat)) : Matrix (Fin 10) (Fin 4) (Cyc 127) :=
  fun j i => ofPoly 127 (ofBits 127 ((t.getD j.val []).getD i.val 0))

/-- The product of two matrices of classes is the matrix of classes of the polynomial product. -/
theorem mulMat_ofPoly {L : Nat} (hL : 0 < L) {ι κ μ : Type} [FinType κ] (M : Matrix ι κ Poly)
    (N : Matrix κ μ Poly) : mulMat (fun i j => ofPoly L (M i j)) (fun j k => ofPoly L (N j k)) =
      fun i k => ofPoly L (mulMat M N i k) := funext fun i => funext fun k => by
  refine Eq.trans ?_ (map_sum (ofPoly_isAdd hL) _).symm
  exact sum_congr fun j => (ofPoly_mul hL _ _).symm

/-- The kernel check for a right inverse. -/
def checkInverse (t : List (List (Option Nat))) (u : List (List Nat)) : Bool :=
  (finList 4).all fun i => (finList 4).all fun k =>
    decide (rem (sum fun j : Fin 10 => shiftPoly 127 (entry t i.val j.val) *
      ofBits 127 ((u.getD j.val []).getD k.val 0)) (modulus 127) = delta i k)

theorem ofPoly_of_rem {L : Nat} {p q : Poly} (h : rem p (modulus L) = q) (r : Fin L) :
    ofPoly L p r = coeff q r.val := by rw [← h]; rfl

theorem coeff_delta {L : Nat} {ι : Type} [FinType ι] (i k : ι) (r : Fin L) :
    coeff (delta i k : Poly) r.val = (delta i k : Cyc L) r := by
  by_cases hik : i = k
  · rw [hik, delta_self, delta_self]
    show coeff (X 0) r.val = decide (r.val = 0)
    rw [coeff_X]; exact decide_eq_decide.mpr eq_comm
  · rw [delta_ne hik, delta_ne hik]; rfl

theorem right_inverse_of_check {t : List (List (Option Nat))} {u : List (List Nat)}
    (h : checkInverse t u = true) : mulMat (shiftMatrix t) (bitsMatrix u) = delta := by
  have e1 : shiftMatrix t = fun i j => ofPoly 127 (shiftPoly 127 (entry t i.val j.val)) := rfl
  have e2 : bitsMatrix u =
      fun j i => ofPoly 127 (ofBits 127 ((u.getD j.val []).getD i.val 0)) := rfl
  rw [e1, e2, mulMat_ofPoly (by decide)]
  refine funext fun i => funext fun k => funext fun r => ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i (mem_finList i)) k (mem_finList k)
  exact (ofPoly_of_rem (of_decide_eq_true h1) r).trans (coeff_delta i k r)

/-- The X checks of the rectangular code. -/
def rectX : Matrix (Fin 4 × Fin 127) (Fin 10 × Fin 127) Bool := expand (shiftMatrix shiftsX)

/-- The Z checks of the rectangular code. -/
def rectZ : Matrix (Fin 4 × Fin 127) (Fin 10 × Fin 127) Bool := expand (shiftMatrix shiftsZ)

theorem checkInverseX : checkInverse shiftsX inverseX = true := by decide +kernel
theorem checkInverseZ : checkInverse shiftsZ inverseZ = true := by decide +kernel

theorem rank_rectX : rank rectX = 508 :=
  (rank_of_right_inverse (right_inverse_of_check checkInverseX)).trans (by rw [card_fin])

theorem rank_rectZ : rank rectZ = 508 :=
  (rank_of_right_inverse (right_inverse_of_check checkInverseZ)).trans (by rw [card_fin])

/-- The conjugate of the class of a monomial is the class of the opposite monomial. -/
theorem star_shift {L : Nat} (hL : 0 < L) {s : Nat} (hs : s ≤ L) :
    star (ofPoly L (X (L - s))) = ofPoly L (X s) := by
  have h1 := star_X_mul_X hL (L - s)
  have h2 : ofPoly L (X (L - s)) * ofPoly L (X s) = 1 := by
    rw [← ofPoly_mul hL, ← X_add, Nat.sub_add_cancel hs, ← ofPoly_one hL, ofPoly_eq_iff hL]
    exact dvd_refl _
  have h3 := congrArg (star (ofPoly L (X (L - s))) * ·) h2
  have h4 : star (ofPoly L (X (L - s))) * (ofPoly L (X (L - s)) * ofPoly L (X s)) =
      star (ofPoly L (X (L - s))) * 1 := h3
  rw [← mul_assoc, h1, one_mul, mul_one] at h4
  exact h4.symm

/-- The polynomial of the conjugate of a shift. -/
def shiftPolyStar : Option Nat → Poly
  | none => 0
  | some s => X s

theorem star_entry : ∀ o : Option Nat, (∀ s, o = some s → s ≤ 127) →
    star (ofPoly 127 (shiftPoly 127 o)) = ofPoly 127 (shiftPolyStar o)
  | none, _ => by
    show star (ofPoly 127 0) = ofPoly 127 0
    rw [(ofPoly_isAdd (by decide)).map_zero, star_zero]
  | some s, h => star_shift (by decide) (h s rfl)

theorem shift_bound (i : Fin 4) (j : Fin 10) :
    (entry shiftsZ i.val j.val).all (fun s => decide (s ≤ 127)) = true := by
  revert i j; decide

/-- The product of the X checks with the conjugate transpose of the Z checks, over polynomials. -/
def rectProduct (i k : Fin 4) : Poly :=
  mulMat (fun (i : Fin 4) (j : Fin 10) => shiftPoly 127 (entry shiftsX i.val j.val))
    (fun (j : Fin 10) (k : Fin 4) => shiftPolyStar (entry shiftsZ k.val j.val)) i k

theorem rectProduct_zero : ∀ i k : Fin 4, rem (rectProduct i k) (modulus 127) = 0 := by
  decide +kernel

theorem rect_orthogonal : mulMat rectX (transpose rectZ) = 0 := by
  rw [rectX, rectZ, transpose_expand, mulMat_expand]
  have e : adjoint (shiftMatrix shiftsZ) =
      fun j k => ofPoly 127 (shiftPolyStar (entry shiftsZ k.val j.val)) :=
    funext fun j => funext fun k => star_entry _ fun s hs => by
      have := shift_bound k j
      rw [hs] at this
      exact of_decide_eq_true this
  rw [e, show shiftMatrix shiftsX = fun i j => ofPoly 127 (shiftPoly 127 (entry shiftsX i.val j.val))
    from rfl, mulMat_ofPoly (by decide)]
  refine funext fun p => funext fun q => ?_
  show coeff (rem (rectProduct p.1 q.1) (modulus 127)) _ = false
  rw [rectProduct_zero]; rfl

/-- **The rectangular code** with 1270 qubits has 254 logical qubits. -/
theorem rect_dimension : card (Fin 10 × Fin 127) = 1270 ∧ logicalQubits rectX rectZ = 254 ∧
    HasQuotDim (Ker rectX) (Im (transpose rectZ)) 254 := by
  have hn : card (Fin 10 × Fin 127) = 1270 := by rw [card_prod, card_fin, card_fin]
  have h : logicalQubits rectX rectZ = 254 := by
    rw [logicalQubits, hn, rank_rectX, rank_rectZ]
  exact ⟨hn, h, h ▸ (css_dimension rect_orthogonal).2⟩

end QldpcKunneth

