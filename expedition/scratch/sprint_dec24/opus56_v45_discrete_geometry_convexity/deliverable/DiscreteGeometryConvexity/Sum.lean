/-!
# Exact rational sums and vectors

`Rat` is the type of normalised fractions from the Lean core library. A vector of dimension `d` is a
function `Fin d → Rat`. `sum n f` adds the `n` values of `f`.
-/

namespace DiscreteGeometryConvexity

/-- Vectors with `d` rational coordinates. -/
abbrev Vec (d : Nat) := Fin d → Rat

/-- **The rational numbers form an ordered field.** -/
theorem rat_ordered_field (a b c : Rat) :
    (a + b) + c = a + (b + c) ∧ a + b = b + a ∧ a + 0 = a ∧ a + -a = 0 ∧
    (a * b) * c = a * (b * c) ∧ a * b = b * a ∧ a * 1 = a ∧ (a ≠ 0 → a * a⁻¹ = 1) ∧
    a * (b + c) = a * b + a * c ∧ (0 : Rat) ≠ 1 ∧
    a ≤ a ∧ (a ≤ b → b ≤ a → a = b) ∧ (a ≤ b → b ≤ c → a ≤ c) ∧ (a ≤ b ∨ b ≤ a) ∧
    (a ≤ b → a + c ≤ b + c) ∧ (0 ≤ a → 0 ≤ b → 0 ≤ a * b) := by
  refine ⟨Rat.add_assoc a b c, Rat.add_comm a b, Rat.add_zero a, Rat.add_neg_cancel a, Rat.mul_assoc a b c,
    Rat.mul_comm a b, Rat.mul_one a, Rat.mul_inv_cancel a, Rat.mul_add a b c, by decide, Rat.le_refl,
    Rat.le_antisymm, Rat.le_trans, Rat.le_total, by grind, Rat.mul_nonneg⟩

/-- The sum of the values of `f`. -/
def sum : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + sum n (fun i => f i.succ)

theorem sum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : sum n f = sum n g :=
  congrArg (sum n) (funext h)

theorem sum_zero : ∀ n, sum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [sum, sum_zero n, Rat.add_zero]

theorem sum_eq_zero {n : Nat} {f : Fin n → Rat} (h : ∀ i, f i = 0) : sum n f = 0 := by
  rw [sum_congr h, sum_zero]

theorem sum_add : ∀ (n : Nat) (f g : Fin n → Rat), sum n (fun i => f i + g i) = sum n f + sum n g
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, f, g => by simp only [sum]; rw [sum_add n]; grind

theorem sum_mul_left : ∀ (n : Nat) (a : Rat) (f : Fin n → Rat), sum n (fun i => a * f i) = a * sum n f
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, a, f => by simp only [sum]; rw [sum_mul_left n]; grind

theorem sum_mul_right (n : Nat) (a : Rat) (f : Fin n → Rat) : sum n (fun i => f i * a) = sum n f * a := by
  rw [Rat.mul_comm, ← sum_mul_left]; exact sum_congr fun i => Rat.mul_comm _ _

theorem sum_neg (n : Nat) (f : Fin n → Rat) : sum n (fun i => -f i) = -sum n f := by
  rw [show -sum n f = (-1) * sum n f by grind, ← sum_mul_left]; exact sum_congr fun i => by grind

theorem sum_sub (n : Nat) (f g : Fin n → Rat) : sum n (fun i => f i - g i) = sum n f - sum n g := by
  rw [show sum n f - sum n g = sum n f + -sum n g by grind, ← sum_neg, ← sum_add]
  exact sum_congr fun i => by grind

theorem sum_comm : ∀ (n m : Nat) (f : Fin n → Fin m → Rat),
    sum n (fun i => sum m (f i)) = sum m (fun j => sum n (fun i => f i j))
  | 0, m, _ => by simp only [sum]; exact (sum_zero m).symm
  | n + 1, m, f => by simp only [sum]; rw [sum_comm n m, sum_add]

theorem sum_nonneg : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 ≤ f i) → 0 ≤ sum n f
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, f, h => by
    simp only [sum]
    have h1 := h 0
    have h2 := sum_nonneg (f := fun i : Fin n => f i.succ) fun i => h i.succ
    grind

theorem sum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : sum n f ≤ sum n g := by
  have := sum_nonneg (f := fun i => g i - f i) fun i => by have := h i; grind
  rw [sum_sub] at this; grind

/-- A sum of nonnegative numbers is at least each of them. -/
theorem le_sum : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 ≤ f i) → ∀ j, f j ≤ sum n f
  | n + 1, f, h, j => by
    simp only [sum]
    have h2 := sum_nonneg (f := fun i : Fin n => f i.succ) fun i => h i.succ
    have h1 := h 0
    refine Fin.cases ?_ (fun k => ?_) j
    · grind
    · have := le_sum (f := fun i : Fin n => f i.succ) (fun i => h i.succ) k
      grind

theorem eq_zero_of_sum_eq_zero {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (h0 : sum n f = 0) (j : Fin n) :
    f j = 0 := by
  have := le_sum h j
  have := h j
  grind

/-- A sum with one non-zero term. -/
theorem sum_single : ∀ {n : Nat} (j : Fin n) (f : Fin n → Rat), (∀ i, i ≠ j → f i = 0) → sum n f = f j
  | n + 1, j, f, h => by
    simp only [sum]
    revert h
    refine Fin.cases (fun h => ?_) (fun k h => ?_) j
    · rw [sum_eq_zero fun i => h i.succ (Fin.succ_ne_zero i)]; grind
    · rw [sum_single k (fun i => f i.succ) fun i hi => h i.succ fun e => hi (Fin.succ_inj.1 e),
        h 0 fun e => Fin.succ_ne_zero k e.symm]; grind

/-- The Kronecker symbol. -/
def delta {n : Nat} (i j : Fin n) : Rat := if i = j then 1 else 0

theorem delta_self {n : Nat} (i : Fin n) : delta i i = 1 := by simp [delta]

theorem delta_ne {n : Nat} {i j : Fin n} (h : i ≠ j) : delta i j = 0 := by simp [delta, h]

theorem sum_delta {n : Nat} (j : Fin n) (f : Fin n → Rat) : sum n (fun i => f i * delta i j) = f j := by
  rw [sum_single j _ fun i hi => by rw [delta_ne hi, Rat.mul_zero], delta_self, Rat.mul_one]

/-! ## Leaving out one index -/

/-- The increasing map `Fin n → Fin (n + 1)` that leaves out `j`. -/
def skip {n : Nat} (j : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem skip_ne {n : Nat} (j : Fin (n + 1)) (i : Fin n) : skip j i ≠ j := by
  intro h
  have h := congrArg Fin.val h
  simp only [skip] at h
  split at h <;> simp at h <;> omega

theorem skip_inj {n : Nat} (j : Fin (n + 1)) {a b : Fin n} (h : skip j a = skip j b) : a = b := by
  have h := congrArg Fin.val h
  apply Fin.ext
  simp only [skip] at h
  split at h <;> split at h <;> simp at h <;> omega

theorem exists_skip {n : Nat} (j i : Fin (n + 1)) (h : i ≠ j) : ∃ k, skip j k = i := by
  have h' : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  by_cases g : i.1 < j.1
  · exact ⟨⟨i.1, by omega⟩, by apply Fin.ext; simp [skip, g]⟩
  · exact ⟨⟨i.1 - 1, by omega⟩, by apply Fin.ext; simp only [skip]; split <;> simp <;> omega⟩

theorem skip_zero {n : Nat} (i : Fin n) : skip 0 i = i.succ := by
  apply Fin.ext; simp [skip]

theorem skip_succ_zero {n : Nat} (j : Fin (n + 1)) : skip j.succ 0 = 0 := by
  apply Fin.ext; simp [skip]

theorem skip_succ_succ {n : Nat} (j : Fin (n + 1)) (i : Fin n) : skip j.succ i.succ = (skip j i).succ := by
  apply Fin.ext; simp only [skip, Fin.val_succ]; split <;> split <;> simp <;> omega

/-- One term can be taken out of a sum. -/
theorem sum_skip : ∀ {n : Nat} (j : Fin (n + 1)) (f : Fin (n + 1) → Rat),
    sum (n + 1) f = f j + sum n (fun i => f (skip j i))
  | 0, j, f => by rw [show j = 0 from Fin.ext (by omega)]; rfl
  | n + 1, j, f => by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [sum]; simp only [skip_zero]
    · rw [sum, sum_skip k (fun i => f i.succ)]
      simp only [sum, skip_succ_zero, skip_succ_succ]
      grind

/-! ## Two blocks -/

/-- Two finite sequences one after the other. -/
def app {α : Type} {n m : Nat} (f : Fin n → α) (g : Fin m → α) (i : Fin (n + m)) : α :=
  if h : i.1 < n then f ⟨i.1, h⟩ else g ⟨i.1 - n, by omega⟩

/-- The position of `i` in the first block. -/
def inl {n : Nat} (m : Nat) (i : Fin n) : Fin (n + m) := ⟨i.1, by omega⟩

/-- The position of `j` in the second block. -/
def inr (n : Nat) {m : Nat} (j : Fin m) : Fin (n + m) := ⟨n + j.1, by omega⟩

theorem app_inl {α : Type} {n m : Nat} (f : Fin n → α) (g : Fin m → α) (i : Fin n) :
    app f g (inl m i) = f i := by simp [app, inl]

theorem app_inr {α : Type} {n m : Nat} (f : Fin n → α) (g : Fin m → α) (j : Fin m) :
    app f g (inr n j) = g j := by
  have h : ¬ n + j.1 < n := by omega
  rw [app, dite_eq_right (show ¬ (inr n j).1 < n from h)]
  exact congrArg g (Fin.ext (Nat.add_sub_cancel_left ..))

theorem sum_last : ∀ {n : Nat} (f : Fin (n + 1) → Rat),
    sum (n + 1) f = sum n (fun i => f i.castSucc) + f (Fin.last n)
  | 0, f => by simp only [sum]; exact Rat.add_comm _ _
  | n + 1, f => by
    rw [sum, sum_last (fun i => f i.succ), sum, ← Rat.add_assoc]; rfl

theorem sum_blocks {n : Nat} : ∀ {m : Nat} (f : Fin (n + m) → Rat),
    sum (n + m) f = sum n (fun i => f (inl m i)) + sum m (fun j => f (inr n j))
  | 0, f => by simp only [sum]; exact (Rat.add_zero _).symm
  | m + 1, f => by
    rw [sum_last (n := m), ← Rat.add_assoc]
    exact (sum_last (n := n + m) f).trans
      (congrArg (· + _) (sum_blocks (m := m) fun i => f i.castSucc))

/-! ## Dot products and extremal indices -/

/-- The dot product. -/
def dot {d : Nat} (x y : Vec d) : Rat := sum d fun i => x i * y i

theorem dot_comm {d : Nat} (x y : Vec d) : dot x y = dot y x := sum_congr fun _ => Rat.mul_comm _ _

theorem dot_add {d : Nat} (x y z : Vec d) : dot x (fun i => y i + z i) = dot x y + dot x z := by
  rw [dot, dot, dot, ← sum_add]; exact sum_congr fun _ => Rat.mul_add _ _ _

theorem dot_smul {d : Nat} (x y : Vec d) (a : Rat) : dot x (fun i => a * y i) = a * dot x y := by
  rw [dot, dot, ← sum_mul_left]; exact sum_congr fun i => by grind

theorem dot_neg {d : Nat} (x y : Vec d) : dot x (fun i => -y i) = -dot x y := by
  rw [dot, dot, ← sum_neg]; exact sum_congr fun i => by grind

theorem dot_sum {d m : Nat} (x : Vec d) (l : Fin m → Rat) (p : Fin m → Vec d) :
    dot x (fun k => sum m fun j => l j * p j k) = sum m (fun j => l j * dot x (p j)) := by
  simp only [dot, ← sum_mul_left]
  rw [sum_comm]
  exact sum_congr fun j => sum_congr fun k => by grind

theorem dot_nonneg {d : Nat} {x y : Vec d} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ dot x y :=
  sum_nonneg fun i => Rat.mul_nonneg (hx i) (hy i)

/-- Among finitely many indices with a property, one has the least value. -/
theorem exists_min : ∀ {n : Nat} (P : Fin n → Prop) (f : Fin n → Rat), (∃ i, P i) →
    ∃ j, P j ∧ ∀ i, P i → f j ≤ f i
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, P, f, h => by
    by_cases ht : ∃ i : Fin n, P i.succ
    · obtain ⟨j, hj, hm⟩ := exists_min (fun i : Fin n => P i.succ) (fun i => f i.succ) ht
      by_cases h0 : P 0 ∧ f 0 ≤ f j.succ
      · exact ⟨0, h0.1, fun i => Fin.cases (fun _ => Rat.le_refl)
          (fun k hk => Rat.le_trans h0.2 (hm k hk)) i⟩
      · refine ⟨j.succ, hj, fun i => Fin.cases (fun hp => ?_) (fun k hk => hm k hk) i⟩
        exact (Rat.le_total (a := f j.succ) (b := f 0)).resolve_right fun g => h0 ⟨hp, g⟩
    · obtain ⟨i, hi⟩ := h
      refine ⟨0, ?_, fun k => Fin.cases (fun _ => Rat.le_refl) (fun k hk => absurd ⟨k, hk⟩ ht) k⟩
      revert hi
      exact Fin.cases (fun h => h) (fun k hk => absurd ⟨k, hk⟩ ht) i

end DiscreteGeometryConvexity
