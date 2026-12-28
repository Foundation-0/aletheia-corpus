import CodingHomology.Uniform
/-
The Fano and the non-Fano matroid. Whether a field represents them depends only on whether `2 = 0` in it.
-/
namespace CodingHomology

/-! ### The Fano matroid and its relaxation -/

/-- The seven columns are the nonzero binary vectors of length 3: entry `i` of column `j` is bit `i` of `j + 1`. -/
def fanoMatrix (K : Type) [Field K] : Mat K 3 7 := fun i j => if (j.val + 1) / 2 ^ i.val % 2 = 1 then 1 else 0

/-- The seven lines of the Fano plane. The last one is `{2, 4, 5}`. -/
def fanoLines : List (Places 7) :=
  [three 0 1 2, three 0 3 4, three 0 5 6, three 1 3 5, three 1 4 6, three 2 3 6, three 2 4 5]

/-- Independent in the Fano matroid: at most three points, and not a line. -/
def FanoIndep (s : Places 7) : Prop := card s ≤ 3 ∧ ∀ l ∈ fanoLines, s ≠ l

/-- The same with the last line made independent. -/
def NonFanoIndep (s : Places 7) : Prop := card s ≤ 3 ∧ ∀ l ∈ fanoLines.take 6, s ≠ l

instance (s : Places 7) : Decidable (FanoIndep s) := by unfold FanoIndep; infer_instance
instance (s : Places 7) : Decidable (NonFanoIndep s) := by unfold NonFanoIndep; infer_instance

theorem fano_columns : ∀ s, FanoIndep s ↔ IndepCols (fanoMatrix F2) s := by decide +kernel
theorem nonFano_columns_ternary : ∀ s, NonFanoIndep s ↔ IndepCols (fanoMatrix F3) s := by decide +kernel
theorem nonFano_columns_rational : ∀ s, NonFanoIndep s ↔ IndepCols (fanoMatrix Rat) s := by decide +kernel

/-- A matroid with the independent sets `I`, if some matrix has these independent sets of columns. -/
def ofColumns {K : Type} [Field K] {m n : Nat} (A : Mat K m n) (I : Places n → Prop) (h : ∀ s, I s ↔ IndepCols A s) :
    Matroid n where
  Indep := I
  empty := (h _).2 (columnMatroid A).empty
  subset := fun hs ht => (h _).2 ((columnMatroid A).subset hs ((h _).1 ht))
  exchange := fun hs ht hc => by
    obtain ⟨e, h1, h2, h3⟩ := (columnMatroid A).exchange ((h _).1 hs) ((h _).1 ht) hc
    exact ⟨e, h1, h2, (h _).2 h3⟩

/-- The Fano matroid. -/
def fano : Matroid 7 := ofColumns (fanoMatrix F2) FanoIndep fano_columns

/-- The non-Fano matroid. -/
def nonFano : Matroid 7 := ofColumns (fanoMatrix F3) NonFanoIndep nonFano_columns_ternary

section Characteristic
variable {K : Type} [Field K] {m : Nat} {A : Mat K m 7}

/-- Three dependent columns, any two of them independent, satisfy a relation with three coefficients other than 0. -/
theorem relation_three {n : Nat} {A : Mat K m n} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ¬ IndepCols A (three a b c)) (h1 : IndepCols A (three a a b)) (h2 : IndepCols A (three a a c))
    (h3 : IndepCols A (three b b c)) :
    ∃ x y z : K, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ∀ i, A i a * x + A i b * y + A i c * z = 0 := by
  rw [indep_three hab hac hbc] at h
  -- two columns
  have pair : ∀ {u v : Fin n}, u ≠ v → IndepCols A (three u u v) → ∀ p q : K, (∀ i, A i u * p + A i v * q = 0) → p = 0 ∧ q = 0 := by
    intro u v huv hI p q h0
    have h4 := hI (p ∙ unit u + q ∙ unit v) (fun i hi => by
      have hi : ¬ (i = u ∨ i = u ∨ i = v) := of_decide_eq_false hi
      simp only [add_at, scale_at]
      rw [unit_ne fun e => hi (.inl e.symm), unit_ne fun e => hi (.inr (.inr e.symm))]; grind) (funext fun i => by
        rw [mv_add, mv_scale, mv_scale, mv_unit, mv_unit]
        have := h0 i
        simp only [add_at, scale_at, zero_at]; grind)
    have h5 := congrFun h4 u
    have h6 := congrFun h4 v
    simp only [add_at, scale_at, zero_at] at h5 h6
    rw [unit_self, unit_ne fun e => huv e.symm] at h5
    rw [unit_self, unit_ne huv] at h6
    exact ⟨by grind, by grind⟩
  apply Classical.byContradiction
  intro hn
  apply h
  intro x y z h0
  have hx : x = 0 ∨ y = 0 ∨ z = 0 := Classical.byContradiction fun h4 => by
    rw [not_or, not_or] at h4
    exact hn ⟨x, y, z, h4.1, h4.2.1, h4.2.2, h0⟩
  rcases hx with rfl | rfl | rfl
  · obtain ⟨e1, e2⟩ := pair hbc h3 y z fun i => by have := h0 i; grind
    exact ⟨rfl, e1, e2⟩
  · obtain ⟨e1, e2⟩ := pair hac h2 x z fun i => by have := h0 i; grind
    exact ⟨e1, rfl, e2⟩
  · obtain ⟨e1, e2⟩ := pair hab h1 x y fun i => by have := h0 i; grind
    exact ⟨e1, e2, rfl⟩

/-- What six lines force: coordinates for the points 2, 4 and 5 in the basis 0, 1, 3 with one relation between them. The
points 2, 4, 5 lie on the seventh line iff `2 = 0`. -/
theorem six_lines (dep : ∀ l ∈ fanoLines.take 6, ¬ IndepCols A l) (pairs : ∀ a b : Fin 7, IndepCols A (three a a b))
    (basis : IndepCols A (three 0 1 3)) :
    ¬ IndepCols A (three 2 4 5) ↔ (2 : K) = 0 := by
  have mem : ∀ l, l ∈ fanoLines.take 6 → ¬ IndepCols A l := dep
  have rel : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → three a b c ∈ fanoLines.take 6 →
      ∃ y z : K, y ≠ 0 ∧ z ≠ 0 ∧ ∀ i, A i c = A i a * y + A i b * z := by
    intro a b c hab hac hbc hm
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := relation_three hab hac hbc (mem _ hm) (pairs _ _) (pairs _ _) (pairs _ _)
    refine ⟨-x / z, -y / z, by grind, by grind, fun i => ?_⟩
    have := h i; grind
  obtain ⟨a2, b2, ha2, hb2, h2⟩ := rel 0 1 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a4, c4, ha4, hc4, h4⟩ := rel 0 3 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b5, c5, hb5, hc5, h5⟩ := rel 1 3 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p, q, hp, hq, h6⟩ := rel 0 5 6 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r, s, hr, hs, h6'⟩ := rel 1 4 6 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u, t, hu, ht, h6''⟩ := rel 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rw [indep_three (by decide) (by decide) (by decide)] at basis ⊢
  -- point 6 in three ways
  obtain ⟨e1, e2, e3⟩ := basis (p - s * a4) (q * b5 - r) (q * c5 - s * c4) fun i => by
    have := h4 i; have := h5 i; have := h6 i; have := h6' i; grind
  obtain ⟨e4, e5, e6⟩ := basis (p - u * a2) (q * b5 - u * b2) (q * c5 - t) fun i => by
    have := h2 i; have := h5 i; have := h6 i; have := h6'' i; grind
  constructor
  · intro hdep
    obtain ⟨x, hdep⟩ := Classical.not_forall.1 hdep
    obtain ⟨y, hdep⟩ := Classical.not_forall.1 hdep
    obtain ⟨z, hdep⟩ := Classical.not_forall.1 hdep
    obtain ⟨h0, hne⟩ := Classical.not_imp.1 hdep
    obtain ⟨f1, f2, f3⟩ := basis (x * a2 + y * a4) (x * b2 + z * b5) (y * c4 + z * c5) fun i => by
      have := h0 i; have := h2 i; have := h4 i; have := h5 i; grind
    apply Classical.byContradiction
    intro htwo
    -- x s = -y u, x q = -z u, y q = -z s
    have g1 : x * s + y * u = 0 := by
      have : (x * s + y * u) * a4 = 0 := by grind
      grind
    have g2 : x * q + z * u = 0 := by
      have : (x * q + z * u) * b5 = 0 := by grind
      grind
    have g3 : y * q + z * s = 0 := by
      have : (y * q + z * s) * c5 = 0 := by grind
      grind
    have g4 : 2 * (z * u * s) = 0 := by grind
    have g5 : z = 0 := by grind
    subst g5
    have g6 : x = 0 := by grind
    have g7 : y = 0 := by grind
    exact hne ⟨g6, g7, rfl⟩
  · intro htwo hI
    have := (hI u s q fun i => by
      have := h2 i; have := h4 i; have := h5 i; have := h6 i
      grind).1
    exact hu this

theorem fano_pairs (h : Represents A fano) (a b : Fin 7) : IndepCols A (three a a b) := by
  have : ∀ a b : Fin 7, FanoIndep (three a a b) := by decide +kernel
  exact (h _).1 (this a b)

/-- **A field that represents the Fano matroid satisfies `2 = 0`.** -/
theorem fano_two (h : Represents A fano) : (2 : K) = 0 := by
  have dep : ∀ l ∈ fanoLines, ¬ IndepCols A l := fun l hl hI => ((h l).2 hI).2 l hl rfl
  have h1 : FanoIndep (three 0 1 3) := by decide +kernel
  exact (six_lines (fun l hl => dep l (List.mem_of_mem_take hl)) (fano_pairs h) ((h _).1 h1)).1
    (dep _ (by decide))

/-- **A field that represents the non-Fano matroid satisfies `2 ≠ 0`.** -/
theorem nonFano_two (h : Represents A nonFano) : (2 : K) ≠ 0 := by
  have dep : ∀ l ∈ fanoLines.take 6, ¬ IndepCols A l := fun l hl hI => ((h l).2 hI).2 l hl rfl
  have h0 : ∀ a b : Fin 7, NonFanoIndep (three a a b) := by decide +kernel
  have h1 : NonFanoIndep (three 0 1 3) := by decide +kernel
  have h2 : NonFanoIndep (three 2 4 5) := by decide +kernel
  intro htwo
  exact (six_lines dep (fun a b => (h _).1 (h0 a b)) ((h _).1 h1)).2 htwo ((h _).1 h2)
end Characteristic

/-- The Fano matroid is binary, with the check matrix of the Hamming code. -/
theorem fano_binary : Representable F2 fano := ⟨3, fanoMatrix F2, fano_columns⟩
theorem fano_not_ternary : ¬ Representable F3 fano := fun ⟨_, _, h⟩ => F3.two_ne_zero (fano_two h)
theorem fano_not_rational : ¬ Representable Rat fano := fun ⟨_, _, h⟩ => rat_two_ne_zero (fano_two h)

theorem nonFano_not_binary : ¬ Representable F2 nonFano := fun ⟨_, _, h⟩ => nonFano_two h (by decide)
theorem nonFano_ternary : Representable F3 nonFano := ⟨3, fanoMatrix F3, nonFano_columns_ternary⟩
theorem nonFano_rational : Representable Rat nonFano := ⟨3, fanoMatrix Rat, nonFano_columns_rational⟩

/-- **Neither class contains the other**: the Fano matroid is binary and not ternary, the non-Fano matroid and `U(2, 4)`
are ternary and not binary. -/
theorem binary_ternary_incomparable :
    (Representable F2 fano ∧ ¬ Representable F3 fano) ∧ (Representable F3 nonFano ∧ ¬ Representable F2 nonFano) ∧
      Representable F3 (uniform 2 4) ∧ ¬ Representable F2 (uniform 2 4) :=
  ⟨⟨fano_binary, fano_not_ternary⟩, ⟨nonFano_ternary, nonFano_not_binary⟩, u24_ternary, u24_not_binary⟩

end CodingHomology
