import ExtremalRamsey.Finite

/-!
# Counting on numbers, products and fibres

Bridges between `card`, which is defined for every predicate, and counts that a program can
evaluate; counting pairs; the integer Cauchy-Schwarz inequality; binomial identities.
-/

namespace ExtremalRamsey

universe u v w

/-! ## Counts that can be evaluated -/

/-- The test holds for all numbers below `n`. -/
def allB (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- How many numbers below `n` pass the test. -/
def countB (n : Nat) (p : Nat → Bool) : Nat := ((List.range n).filter p).length

theorem allB_iff {n : Nat} {p : Nat → Bool} : allB n p = true ↔ ∀ i, i < n → p i = true := by
  simp [allB, List.all_eq_true]

theorem countB_congr {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = q i) :
    countB n p = countB n q := by
  unfold countB
  rw [List.filter_congr fun i hi => h i (List.mem_range.1 hi)]

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- On `Fin n` the cardinality is the evaluated count. -/
theorem card_fin (n : Nat) (p : Nat → Bool) : card (fun i : Fin n => p i.1 = true) = countB n p := by
  have h : ((List.finRange n).filter fun i => p i.1).map Fin.val = (List.range n).filter p := by
    rw [← map_val_finRange, List.filter_map]; rfl
  rw [countB, ← h, List.length_map]
  exact card_eq_length ((List.nodup_finRange n).filter _) fun i => by simp [List.mem_filter]

/-- The sum over `Fin n` is the sum over the numbers below `n`. -/
theorem sum_fin (n : Nat) (f : Nat → Nat) : sum (fun i : Fin n => f i.1) = ((List.range n).map f).sum := by
  rw [← map_val_finRange, List.map_map]; rfl

/-- There are `a` numbers below `a` in `Fin n` when `a ≤ n`. -/
theorem card_below {n a : Nat} (h : a ≤ n) : card (fun i : Fin n => i.1 < a) = a := by
  refine Nat.le_antisymm (card_le_of_colour (fun i => i.1) (fun _ h => h) fun x y _ _ e => Fin.ext e) ?_
  have := card_le_of_inj (s := fun _ : Fin a => True) (t := fun i : Fin n => i.1 < a)
    (fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) (fun i _ => i.2)
    fun x y _ _ e => Fin.ext (Fin.mk.inj e)
  rwa [card_univ, size_fin] at this

/-! ## Pairs and fibres -/

section Pairs
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- A sum over pairs is a double sum. -/
theorem sum_prod (f : α × β → Nat) : sum f = sum fun a => sum fun b => f (a, b) := by
  have key : ∀ l : List α, ((l.flatMap fun a => (Fintype.elems (α := β)).map fun b => (a, b)).map f).sum =
      (l.map fun a => ((Fintype.elems (α := β)).map fun b => f (a, b)).sum).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih,
        List.map_map]
      rfl
  exact key _

/-- Counting pairs row by row. -/
theorem card_pairs (R : α → β → Prop) :
    card (fun p : α × β => R p.1 p.2) = sum fun a => card fun b => R a b := by
  classical
  simp only [card_eq_sum]
  exact sum_prod _

/-- The size of a product of two subsets. -/
theorem card_prod (s : α → Prop) (t : β → Prop) :
    card (fun p : α × β => s p.1 ∧ t p.2) = card s * card t := by
  classical
  rw [card_pairs fun a b => s a ∧ t b, Nat.mul_comm, ← sum_ite_const]
  refine sum_congr fun a => ?_
  by_cases h : s a
  · simp only [h, true_and, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte]
    exact card_empty fun _ h => h

/-- Sorting the members of a subset by the value of a map. -/
theorem card_fibres (s : α → Prop) (g : α → β) :
    card s = sum fun b => card fun a => s a ∧ g a = b := by
  rw [← double_count fun a b => s a ∧ g a = b]
  classical
  rw [card_eq_sum]
  refine sum_congr fun a => ?_
  by_cases h : s a
  · simp only [h, true_and, ↓reduceIte]
    rw [← card_eq_one (g a)]
    exact card_congr fun b => eq_comm
  · simp only [h, false_and, ↓reduceIte]
    exact (card_empty fun _ h => h).symm

/-- A constant number `c` of preimages for each member of `t`. -/
theorem card_preimage (t : β → Prop) (g : α → β) (c : Nat)
    (h : ∀ b, t b → card (fun a => g a = b) = c) : card (fun a => t (g a)) = card t * c := by
  classical
  rw [card_fibres _ g, Nat.mul_comm, ← sum_ite_const]
  refine sum_congr fun b => ?_
  by_cases hb : t b
  · simp only [hb, ↓reduceIte]
    rw [← h b hb]
    exact card_congr fun a => ⟨And.right, fun e => ⟨by rw [e]; exact hb, e⟩⟩
  · simp only [hb, ↓reduceIte]
    exact card_empty fun a ha => hb (ha.2 ▸ ha.1)

/-- Summing a function of `g a`, sorted by the value of `g`. -/
theorem sum_fibres (g : α → β) (f : β → Nat) :
    (sum fun a => f (g a)) = sum fun b => card (fun a => g a = b) * f b := by
  classical
  have h : ∀ b, card (fun a => g a = b) * f b = sum fun a => if g a = b then f b else 0 := fun b => by
    rw [sum_ite_const, Nat.mul_comm]
  rw [sum_congr h, sum_comm]
  refine sum_congr fun a => ?_
  rw [sum_single (g a) _ fun b hb => by simp [hb.symm]]
  simp

theorem size_prod : size (α × β) = size α * size β := by
  rw [← card_univ, ← card_univ (α := α), ← card_univ (α := β), ← card_prod]
  exact card_congr fun _ => by simp

end Pairs

/-- A finite type through an injection into a finite type. -/
@[instance_reducible] noncomputable def Fintype.ofInjection {α : Type u} {β : Type v} [Fintype β] (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) : Fintype α where
  elems := by
    classical
    exact (Fintype.elems (α := β)).filterMap fun b => if h : ∃ a, f a = b then some h.choose else none
  nodup := by
    classical
    refine List.Pairwise.filterMap _ ?_ Fintype.nodup
    intro a b hab x hx y hy e
    split at hx <;> simp at hx
    split at hy <;> simp at hy
    rename_i h1 h2
    exact hab (by rw [← h1.choose_spec, ← h2.choose_spec, hx, hy, e])
  complete := by
    classical
    intro x
    refine List.mem_filterMap.2 ⟨f x, Fintype.complete _, ?_⟩
    have h : ∃ a, f a = f x := ⟨x, rfl⟩
    simp only [h, ↓reduceDIte, Option.some.injEq]
    exact hf _ _ h.choose_spec

/-- A nonempty subset has a member where `f` is largest. -/
theorem exists_max {α : Type u} [Fintype α] {s : α → Prop} (f : α → Nat) (h : ∃ x, s x) :
    ∃ x, s x ∧ ∀ y, s y → f y ≤ f x := by
  obtain ⟨x₀, h₀⟩ := h
  have hg := isGreatest_greatest (p := fun n => ∃ x, s x ∧ f x = n) (b := sum f) ⟨x₀, h₀, rfl⟩
    fun n ⟨x, _, e⟩ => e ▸ le_sum x f
  obtain ⟨⟨x, hx, e⟩, hm⟩ := hg
  exact ⟨x, hx, fun y hy => e ▸ hm _ ⟨y, hy, rfl⟩⟩

/-! ## Integer Cauchy-Schwarz -/

theorem two_mul_le_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  · have : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by grind
    omega
  · have : (b + d) * (b + d) + b * b = 2 * ((b + d) * b) + d * d := by grind
    omega

/-- **Cauchy-Schwarz in integers**: `(∑ f)² ≤ n ∑ f²` for `n` summands. -/
theorem sum_sq_le {α : Type u} [Fintype α] (f : α → Nat) :
    sum f * sum f ≤ size α * sum fun x => f x * f x := by
  have h1 : 2 * (sum f * sum f) = sum fun x => sum fun y => 2 * (f x * f y) := by
    simp only [sum_mul]
    rw [sum_congr fun x => Nat.mul_comm (f x) (sum f), sum_mul]
  have h2 : (sum fun x => sum fun y => f x * f x + f y * f y) =
      2 * (size α * sum fun x => f x * f x) := by
    simp only [sum_add, sum_const]
    rw [sum_mul]
    omega
  have h3 := sum_mono fun x => sum_mono fun y => two_mul_le_sq (f x) (f y)
  omega

/-! ## Binomial identities -/

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_one_right : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose, choose_zero_right, choose_one_right n, Nat.add_comm]

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | n, 0, _ => by rw [choose_zero_right]; exact Nat.one_pos
  | n + 1, k + 1, h => Nat.lt_of_lt_of_le (choose_pos (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

/-- `2 C(d, 2) + d = d²`. -/
theorem two_mul_choose_two : ∀ d, 2 * choose d 2 + d = d * d
  | 0 => rfl
  | d + 1 => by
    have := two_mul_choose_two d
    rw [choose, choose_one_right]
    grind

/-- `(n + 1) C(n, k) = (k + 1) C(n + 1, k + 1)`. -/
theorem succ_mul_choose : ∀ n k, (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by rw [choose_eq_zero (Nat.succ_pos k), choose_eq_zero (by omega)]; rfl
  | n + 1, 0 => by rw [choose_zero_right, choose_one_right]; omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have h3 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have h4 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [h3, Nat.mul_add, ← h2]
    have h5 : (k + 1 + 1) * choose (n + 1) (k + 1) = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) :=
      Nat.succ_mul _ _
    rw [h5, ← h1, h4]
    grind

end ExtremalRamsey
