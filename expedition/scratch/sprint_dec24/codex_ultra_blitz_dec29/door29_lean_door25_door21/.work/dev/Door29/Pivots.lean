import Init

/-!
# Symmetric principal pivots for substitution

Work in the coordinates of a basis extracted from the first forms. The
Gram form is the dual norm in those coordinates. The orthogonal projection
criterion below avoids determinants: for every coordinate vector we can
subtract a vector supported on the selected indices to clear its pairings
with those indices. We prove both restrictions nondegenerate.
-/

namespace Door25.Pivot
open Lean.Grind

variable {K : Type u} [Field K] {n : Nat}

abbrev V (K : Type u) (n : Nat) := Fin n → K

def axis (i : Fin n) : V K n := fun j => if i = j then 1 else 0

def clear (x : V K n) (c : K) (y : V K n) : V K n := fun j => x j - c * y j

/-- Symmetric bilinearity in elementary row-operation form and trivial radical. -/
structure Regular (B : V K n → V K n → K) : Prop where
  symm : ∀ x y, B x y = B y x
  row : ∀ x c y z, B (clear x c y) z = B x z - c * B y z
  radical : ∀ x, (∀ i, B x (axis i) = 0) → ∀ i, x i = 0

def Supported (s : List (Fin n)) (x : V K n) := ∀ i, i ∉ s → x i = 0

def Orth (B : V K n → V K n → K) (s : List (Fin n)) (x : V K n) :=
  ∀ i, i ∈ s → B x (axis i) = 0

def Projects (B : V K n → V K n → K) (s : List (Fin n)) :=
  ∀ x : V K n, ∃ y, Orth B s y ∧ ∀ i, i ∉ s → y i = x i

def Nondegenerate (B : V K n → V K n → K) (W : V K n → Prop) :=
  ∀ x, W x → (∀ y, W y → B x y = 0) → ∀ i, x i = 0

variable {B : V K n → V K n → K} {s : List (Fin n)}

theorem sub_zero (x : K) : x - 0 = x := by
  rw [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]

theorem clear_same (x y : V K n) (c : K) (i : Fin n) (h : y i = 0) :
    clear x c y i = x i := by
  rw [clear, h, Semiring.mul_zero, sub_zero]

theorem clear_orth (reg : Regular B) (x y : V K n) (c : K) (z : V K n)
    (h : B y z = 0) : B (clear x c y) z = B x z := by
  rw [reg.row, h, Semiring.mul_zero, sub_zero]

theorem supported_orth (reg : Regular B) {x y : V K n}
    (hx : Supported s x) (hy : Orth B s y) : B x y = 0 := by
  induction s generalizing x with
  | nil =>
    have zero : x = clear x 1 x := by
      funext i
      rw [clear, Semiring.one_mul, AddCommGroup.sub_self]
      exact hx i (by simp)
    have w := reg.row x 1 x y
    rw [Semiring.one_mul, AddCommGroup.sub_self, ← zero] at w
    exact w
  | cons i t ih =>
    have sup : Supported t (clear x (x i) (axis i)) := by
      intro j hj
      by_cases h : i = j
      · subst j
        rw [clear, axis, ite_eq_left rfl, Semiring.mul_one, AddCommGroup.sub_self]
      · rw [clear_same _ _ _ _ (by simp [axis, h])]
        exact hx j (by simp [Ne.symm h, hj])
    have w := ih sup (fun j hj => hy j (List.mem_cons_of_mem i hj))
    rw [clear_orth reg _ _ _ _ ((reg.symm _ _).trans (hy i List.mem_cons_self))] at w
    exact w

/-- The orthogonal residual has the same pairing with every vector
orthogonal to the selected coordinates as the original vector. -/
theorem residual_pairing (reg : Regular B) {x y z : V K n}
    (res : ∀ i, i ∉ s → y i = x i) (hz : Orth B s z) : B y z = B x z := by
  have sup : Supported s (clear y 1 x) := by
    intro i hi
    rw [clear, res i hi, Semiring.one_mul, AddCommGroup.sub_self]
  have w := supported_orth reg sup hz
  rw [reg.row, Semiring.one_mul, Ring.sub_eq_add_neg] at w
  calc
    B y z = (B y z + -(B x z)) + B x z := by
      rw [Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
    _ = B x z := by rw [w, AddCommMonoid.zero_add]

theorem principal_regular (reg : Regular B) (p : Projects B s) :
    Nondegenerate B (Supported s) := by
  intro x hx rad
  have ox : Orth B s x := by
    intro i hi
    apply rad
    intro j hj
    exact ite_eq_right (by intro h; subst j; exact hj hi)
  apply reg.radical x
  intro i
  obtain ⟨y, hy, res⟩ := p (axis i)
  rw [reg.symm, ← residual_pairing reg res ox, reg.symm]
  exact supported_orth reg hx hy

theorem complement_regular (reg : Regular B) (p : Projects B s) :
    Nondegenerate B (Orth B s) := by
  intro x hx rad
  apply reg.radical x
  intro i
  obtain ⟨y, hy, res⟩ := p (axis i)
  rw [reg.symm, ← residual_pairing reg res hx, reg.symm]
  exact rad y hy

/-- Orthogonal elimination of a nonzero pivot. -/
def eliminate (B : V K n → V K n → K) (x y : V K n) (i : Fin n) :=
  clear x (B x (axis i) / B y (axis i)) y

theorem eliminate_axis (reg : Regular B) {i : Fin n} (x y : V K n)
    (h : B y (axis i) ≠ 0) : B (eliminate B x y i) (axis i) = 0 := by
  rw [eliminate, reg.row, Field.div_mul_cancel h, AddCommGroup.sub_self]

theorem eliminate_preserves (reg : Regular B) {i : Fin n} {x y : V K n}
    (hx : Orth B s x) (hy : Orth B s y) : Orth B s (eliminate B x y i) := by
  intro j hj
  rw [eliminate, clear_orth reg _ _ _ _ (hy j hj)]
  exact hx j hj

theorem residual_off {i j : Fin n} {y : V K n}
    (res : ∀ k, k ∉ s → y k = axis i k) (hj : j ∉ s) (hne : j ≠ i) : y j = 0 := by
  rw [res j hj, axis, ite_eq_right (Ne.symm hne)]

theorem pivot_one (reg : Regular B) (p : Projects B s) {i : Fin n}
    {y : V K n} (hy : Orth B s y) (res : ∀ k, k ∉ s → y k = axis i k)
    (h : B y (axis i) ≠ 0) : Projects B (i :: s) := by
  intro x
  obtain ⟨z, hz, r⟩ := p x
  refine ⟨eliminate B z y i, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact eliminate_axis reg z y h
    · exact eliminate_preserves reg hz hy j hj
  · intro j hj
    simp only [List.mem_cons, _root_.not_or] at hj
    rw [eliminate, clear_same _ _ _ _ (residual_off res hj.2 hj.1), r j hj.2]

/-- For a zero diagonal pivot, pair the index with a nonzero off-diagonal
entry. Clearing with the second residual first then the first residual
implements the inverse of the two-by-two Schur pivot. -/
theorem pivot_two (reg : Regular B) (p : Projects B s) {i j : Fin n}
    {u v : V K n} (hu : Orth B s u) (hv : Orth B s v)
    (ru : ∀ k, k ∉ s → u k = axis i k) (rv : ∀ k, k ∉ s → v k = axis j k)
    (zero : B u (axis i) = 0) (cross : B u (axis j) ≠ 0) :
    Projects B (i :: j :: s) := by
  have rev : B v (axis i) ≠ 0 := by
    rw [reg.symm, ← residual_pairing reg ru hv, reg.symm,
      residual_pairing reg rv hu, reg.symm]
    exact cross
  intro x
  obtain ⟨z, hz, r⟩ := p x
  refine ⟨eliminate B (eliminate B z v i) u j, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · rw [eliminate, clear_orth reg _ _ _ _ zero]
      exact eliminate_axis reg z v rev
    · exact eliminate_axis reg _ u cross
    · exact eliminate_preserves reg (eliminate_preserves reg hz hv) hu k hk
  · intro k hk
    simp only [List.mem_cons, _root_.not_or] at hk
    rw [eliminate, clear_same _ _ _ _ (residual_off ru hk.2.2 hk.1),
      eliminate, clear_same _ _ _ _ (residual_off rv hk.2.2 hk.2.1), r k hk.2.2]

theorem step (reg : Regular B) (p : Projects B s) (nd : s.Nodup) (lt : s.length < n) :
    ∃ t : List (Fin n), Projects B t ∧ t.Nodup ∧
      (t.length = s.length + 1 ∨ t.length = s.length + 2) := by
  have missing : ∃ i, i ∉ s := by
    apply Classical.byContradiction
    intro all
    have sub : List.finRange n ⊆ s := by
      intro i _
      exact Classical.byContradiction fun hi => all ⟨i, hi⟩
    have count := (List.nodup_finRange n).length_le_of_subset sub
    rw [List.length_finRange] at count
    omega
  obtain ⟨i, hi⟩ := missing
  obtain ⟨u, hu, ru⟩ := p (axis i)
  by_cases z : B u (axis i) = 0
  · have nz : ¬∀ j, B u (axis j) = 0 := by
      intro all
      have eq := reg.radical u all i
      rw [ru i hi, axis, ite_eq_left rfl] at eq
      exact Field.zero_ne_one eq.symm
    obtain ⟨j, cross⟩ := Classical.not_forall.mp nz
    have hj : j ∉ s := fun h => cross (hu j h)
    have ne : i ≠ j := by
      intro e
      subst j
      exact cross z
    obtain ⟨v, hv, rv⟩ := p (axis j)
    refine ⟨i :: j :: s, pivot_two reg p hu hv ru rv z cross, ?_, Or.inr rfl⟩
    simp [ne, hi, hj, nd]
  · exact ⟨i :: s, pivot_one reg p hu ru z, List.nodup_cons.mpr ⟨hi, nd⟩, Or.inl rfl⟩

/-- Starting with any valid selection of size at most k, extend by
principal pivots until the size first reaches k or k+1. -/
theorem iterate {s : List (Fin n)} (reg : Regular B) {k : Nat} (hk : k ≤ n) (p : Projects B s)
    (nd : s.Nodup) (hs : s.length ≤ k + 1) :
    ∃ t : List (Fin n), Projects B t ∧ t.Nodup ∧
      (t.length = k ∨ t.length = k + 1) := by
  by_cases lt : s.length < k
  · obtain ⟨t, pt, nt, sz⟩ := step reg p nd (Nat.lt_of_lt_of_le lt hk)
    exact iterate reg hk pt nt (by omega)
  · exact ⟨s, p, nd, by omega⟩
termination_by k - s.length
decreasing_by omega

theorem principal_stops (reg : Regular B) {k : Nat} (hk : k ≤ n) :
    ∃ s : List (Fin n), s.Nodup ∧ (s.length = k ∨ s.length = k + 1) ∧
      Projects B s ∧ Nondegenerate B (Supported s) ∧ Nondegenerate B (Orth B s) := by
  have p : Projects B [] := fun x => ⟨x, by simp [Orth], fun _ _ => rfl⟩
  obtain ⟨s, ps, nd, len⟩ := iterate reg hk p (by simp) (by simp)
  exact ⟨s, nd, len, ps, principal_regular reg ps, complement_regular reg ps⟩

/-- Four or five basis forms can be annihilated while preserving a
nondegenerate restriction. -/
theorem split_stops {G : V K 8 → V K 8 → K} (reg : Regular G) :
    ∃ s : List (Fin 8), s.Nodup ∧ (s.length = 4 ∨ s.length = 5) ∧
      Projects G s ∧ Nondegenerate G (Supported s) ∧ Nondegenerate G (Orth G s) :=
  principal_stops reg (k := 4) (by decide)


/-- The unselected coordinates parametrize the annihilator bijectively:
existence is Projects; this is injectivity. -/
theorem residual_unique (reg : Regular B) (p : Projects B s) {x y : V K n}
    (ox : Orth B s x) (oy : Orth B s y) (he : ∀ i, i ∉ s → x i = y i) :
    x = y := by
  have hs : Supported s (clear x 1 y) := by
    intro i hi
    rw [clear, he i hi, Semiring.one_mul, AddCommGroup.sub_self]
  have ho : Orth B s (clear x 1 y) := by
    intro i hi
    rw [clear_orth reg _ _ _ _ (oy i hi), ox i hi]
  funext i
  have hz := principal_regular reg p _ hs
    (fun z hz => (reg.symm _ _).trans (supported_orth reg hz ho)) i
  rw [clear, Semiring.one_mul, AddCommGroup.sub_eq_zero_iff] at hz
  exact hz

def outside (s : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => !decide (i ∈ s))

theorem outside_mem (i : Fin n) : i ∈ outside s ↔ i ∉ s := by
  simp [outside, List.mem_finRange]

theorem outside_length (nd : s.Nodup) : s.length + (outside s).length = n := by
  let t := (List.finRange n).filter (fun i => decide (i ∈ s))
  have nt : t.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have e : s.length = t.length := by
    apply Nat.le_antisymm
    · apply nd.length_le_of_subset
      intro i hi
      simp [t, List.mem_finRange, hi]
    · apply nt.length_le_of_subset
      intro i hi
      simpa only [t, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hi
  have h := (List.filter_append_perm (fun i => decide (i ∈ s)) (List.finRange n)).length_eq
  rw [List.length_append, List.length_finRange] at h
  rw [e]
  exact h

end Door25.Pivot
