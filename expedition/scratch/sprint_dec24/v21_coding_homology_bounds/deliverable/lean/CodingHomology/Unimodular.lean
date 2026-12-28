import CodingHomology.Regular
/-
Integer matrices and their determinants. Determinants 0, 1 and -1 survive in every field, a determinant 2 vanishes in the
field with two elements. No integer matrix that reduces to the check matrix of the Hamming code avoids larger
determinants.
-/
namespace CodingHomology

/-! ### Determinants -/

/-- All places except `p`, in order. -/
def minor {R : Type} {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (p : Fin (n + 1)) : Fin n → Fin n → R :=
  fun i j => A (skip p i) j.succ

/-- The determinant, expanded along the first column. -/
def det {R : Type} [CommRing R] : {n : Nat} → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | _ + 1, A => sum fun i => (if i.val % 2 = 0 then A i 0 else -A i 0) * det (minor A i)

/-- Indices in increasing order. -/
def Increasing {k n : Nat} (f : Fin k → Fin n) : Prop := ∀ i j, i.val < j.val → (f i).val < (f j).val

/-- **Totally unimodular**: every square submatrix has the determinant 0, 1 or -1. -/
def Unimodular {m n : Nat} (A : Mat Int m n) : Prop :=
  ∀ k (r : Fin k → Fin m) (c : Fin k → Fin n), Increasing r → Increasing c → (det fun i j => A (r i) (c j)).natAbs ≤ 1

/-- The determinant of three columns of a matrix with three rows. -/
def det3 {R : Type} [CommRing R] {n : Nat} (A : Mat R 3 n) (a b c : Fin n) : R :=
  A 0 a * (A 1 b * A 2 c - A 1 c * A 2 b) - A 0 b * (A 1 a * A 2 c - A 1 c * A 2 a) + A 0 c * (A 1 a * A 2 b - A 1 b * A 2 a)

theorem det_three {R : Type} [CommRing R] {n : Nat} (A : Mat R 3 n) (a b c : Fin n) :
    det (fun i j => A i (if j.val = 0 then a else if j.val = 1 then b else c)) = det3 A a b c := by
  show (A 0 a) * ((A 1 b) * ((A 2 c) * 1 + 0) + ((-(A 2 b)) * ((A 1 c) * 1 + 0) + 0))
    + ((-(A 1 a)) * ((A 0 b) * ((A 2 c) * 1 + 0) + ((-(A 2 b)) * ((A 0 c) * 1 + 0) + 0))
    + ((A 2 a) * ((A 0 b) * ((A 1 c) * 1 + 0) + ((-(A 1 b)) * ((A 0 c) * 1 + 0) + 0)) + 0)) = _
  unfold det3; grind

section Three
variable {K : Type} [Field K] {n : Nat}

/-- Determinants of products, for three rows. -/
theorem det3_mul (A : Mat K 3 3) (B : Mat K 3 3) : det3 (mm A B) 0 1 2 = det3 A 0 1 2 * det3 B 0 1 2 := by
  have e : ∀ i j, mm A B i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := fun i j => by
    show A i 0 * B 0 j + (A i 1 * B 1 j + (A i 2 * B 2 j + 0)) = _; grind
  unfold det3
  simp only [e]
  grind

/-- **Three columns are independent iff their determinant is not 0.** -/
theorem indep_iff_det (A : Mat K 3 n) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IndepCols A (three a b c) ↔ det3 A a b c ≠ 0 := by
  rw [indep_three hab hac hbc]
  constructor
  · intro h h0
    let P : Mat K 3 3 := fun i j => A i (if j.val = 0 then a else if j.val = 1 then b else c)
    have hP : Injective P := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := h (v 0) (v 1) (v 2) fun i => by
        have : A i a * v 0 + (A i b * v 1 + (A i c * v 2 + 0)) = 0 := congrFun hv i
        grind
      funext j
      have := j.isLt
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
      · rw [show j = 0 from Fin.ext hj]; exact h1
      · rw [show j = 1 from Fin.ext hj]; exact h2
      · rw [show j = 2 from Fin.ext hj]; exact h3
    obtain ⟨N, hN, _⟩ := inverse_of_injective hP
    have h1 := det3_mul P N
    rw [hN] at h1
    have h2 : det3 P 0 1 2 = 0 := h0
    have h3 : det3 (one K 3) 0 1 2 = 1 := by
      show (1 : K) * (1 * 1 - 0 * 0) - 0 * (0 * 1 - 0 * 0) + 0 * (0 * 0 - 1 * 0) = 1
      grind
    rw [h2, h3] at h1
    exact one_ne_zero (K := K) (by grind)
  · intro hd x y z h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    unfold det3 at hd
    generalize A 0 a = a0 at *
    generalize A 1 a = a1 at *
    generalize A 2 a = a2 at *
    generalize A 0 b = b0 at *
    generalize A 1 b = b1 at *
    generalize A 2 b = b2 at *
    generalize A 0 c = c0 at *
    generalize A 1 c = c1 at *
    generalize A 2 c = c2 at *
    generalize hD : a0 * (b1 * c2 - c1 * b2) - b0 * (a1 * c2 - c1 * a2) + c0 * (a1 * b2 - b1 * a2) = D at *
    -- Cramer's rule
    have e1 : D * x = 0 := by
      have : D * x = (b1 * c2 - c1 * b2) * (a0 * x + b0 * y + c0 * z) - (b0 * c2 - c0 * b2) * (a1 * x + b1 * y + c1 * z)
          + (b0 * c1 - c0 * b1) * (a2 * x + b2 * y + c2 * z) := by rw [← hD]; grind
      rw [this, h0, h1, h2]; grind
    have e2 : D * y = 0 := by
      have : D * y = -(a1 * c2 - c1 * a2) * (a0 * x + b0 * y + c0 * z) + (a0 * c2 - c0 * a2) * (a1 * x + b1 * y + c1 * z)
          - (a0 * c1 - c0 * a1) * (a2 * x + b2 * y + c2 * z) := by rw [← hD]; grind
      rw [this, h0, h1, h2]; grind
    have e3 : D * z = 0 := by
      have : D * z = (a1 * b2 - b1 * a2) * (a0 * x + b0 * y + c0 * z) - (a0 * b2 - b0 * a2) * (a1 * x + b1 * y + c1 * z)
          + (a0 * b1 - b0 * a1) * (a2 * x + b2 * y + c2 * z) := by rw [← hD]; grind
      rw [this, h0, h1, h2]; grind
    exact ⟨by grind, by grind, by grind⟩

/-- A set with three members. -/
theorem three_of_card {s : Places n} (h : card s = 3) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = three a b c := by
  obtain ⟨p, hp, hs⟩ : ∃ p : Fin 3 → Fin n, (∀ i j, p i = p j → i = j) ∧ ∀ i, s i = true ↔ ∃ j, p j = i := h ▸ exists_list s
  exact ⟨p 0, p 1, p 2, fun e => absurd (hp _ _ e) (by decide), fun e => absurd (hp _ _ e) (by decide),
    fun e => absurd (hp _ _ e) (by decide), set_ext fun i => by
      rw [hs]; unfold three; rw [decide_eq_true_eq]
      constructor
      · rintro ⟨j, rfl⟩
        have := j.isLt
        rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
        · exact .inl (by rw [show j = 0 from Fin.ext hj])
        · exact .inr (.inl (by rw [show j = 1 from Fin.ext hj]))
        · exact .inr (.inr (by rw [show j = 2 from Fin.ext hj]))
      · rintro (h | h | h)
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩⟩

/-- Two matrices with three rows, over any two fields, have the same independent sets of columns if they have the same
independent triples, and there is one. -/
theorem agree_of_triples {K' : Type} [Field K'] {A : Mat K 3 n} {B : Mat K' 3 n}
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (IndepCols A (three a b c) ↔ IndepCols B (three a b c)))
    (h0 : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IndepCols A (three a b c)) (s : Places n) : IndepCols A s ↔ IndepCols B s := by
  have key : ∀ {K K' : Type} [Field K] [Field K'] {A : Mat K 3 n} {B : Mat K' 3 n},
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → IndepCols A (three a b c) → IndepCols B (three a b c)) →
      (∃ t, card t = 3 ∧ IndepCols A t) → ∀ s, IndepCols A s → IndepCols B s := by
    intro K K' _ _ A B h ⟨t, ht, h0⟩ s hs
    have hle : ∀ u, IndepCols A u → card u ≤ 3 := fun u hu => by
      obtain ⟨p, hp, h1⟩ := exists_list u
      exact ((indepCols_iff A hp h1).1 hu).le
    obtain ⟨u, h1, _, h2, h3⟩ := (columnMatroid A).extend hs h0
    have h4 := hle u h2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := three_of_card (s := u) (by omega)
    exact indepCols_mono h1 (h a b c hab hac hbc h2)
  obtain ⟨a, b, c, hab, hac, hbc, h1⟩ := h0
  have h2 : card (three a b c) = 3 := by
    have e : three a b c = add (add (three a a a) b) c := set_ext fun i => by
      rw [add_iff, add_iff]; unfold three; simp only [decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inl (.inl h))
        · exact .inl (.inr h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inl (h.elim id fun h => h.elim id id)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    have e1 : card (three a a a) = 1 := by
      refine (sum_single a _ fun j hj => ite_eq_right fun h => hj ?_).trans (ite_eq_left (decide_eq_true (.inl rfl)))
      exact (of_decide_eq_true h).elim id fun h => h.elim id id
    rw [e, card_add, card_add, e1]
    · exact decide_eq_false_iff_not.2 fun h => hab (h.elim id fun h => h.elim id id).symm
    · refine Bool.eq_false_iff.2 fun h => ?_
      rcases add_iff.1 h with h | h
      · exact hac ((of_decide_eq_true h).elim id fun h => h.elim id id).symm
      · exact hbc h.symm
  exact ⟨key (fun a b c h1 h2 h3 => (h a b c h1 h2 h3).1) ⟨_, h2, h1⟩ s,
    key (fun a b c h1 h2 h3 => (h a b c h1 h2 h3).2) ⟨_, h2, (h a b c hab hac hbc).1 h1⟩ s⟩
end Three

/-! ### Integer matrices read in a field -/

section Integers
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Field K] {n : Nat}

/-- An integer matrix with its entries read in a field. -/
def cast (K : Type) [Field K] {m n : Nat} (A : Mat Int m n) : Mat K m n := fun i j => (A i j : K)

theorem cast_det3 (A : Mat Int 3 n) (a b c : Fin n) : det3 (cast K A) a b c = ((det3 A a b c : Int) : K) := by
  unfold det3 cast
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul]

theorem intCast_unit {z : Int} (h : z.natAbs ≤ 1) : (z : K) ≠ 0 ↔ z ≠ 0 := by
  have h1 : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases h1 with rfl | rfl | rfl
  · rw [Lean.Grind.Ring.intCast_zero]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [Lean.Grind.Ring.intCast_one]; exact ⟨fun _ => by decide, fun _ => one_ne_zero⟩
  · rw [Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one]
    exact ⟨fun _ => by decide, fun _ h => one_ne_zero (K := K) (by grind)⟩

/-- **Determinants 0, 1, -1 give the same matroid over every field.** Here for three rows. -/
theorem same_over_all_fields {A : Mat Int 3 n} (h : ∀ a b c, (det3 A a b c).natAbs ≤ 1)
    (h0 : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ det3 A a b c ≠ 0) (K K' : Type) [Field K] [Field K'] (s : Places n) :
    IndepCols (cast K A) s ↔ IndepCols (cast K' A) s := by
  have e : ∀ (K : Type) [Field K] a b c, a ≠ b → a ≠ c → b ≠ c → (IndepCols (cast K A) (three a b c) ↔ det3 A a b c ≠ 0) := by
    intro K _ a b c h1 h2 h3
    rw [indep_iff_det _ h1 h2 h3, cast_det3, intCast_unit (h a b c)]
  refine agree_of_triples (fun a b c h1 h2 h3 => (e K a b c h1 h2 h3).trans (e K' a b c h1 h2 h3).symm) ?_ s
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h0
  exact ⟨a, b, c, h1, h2, h3, (e K a b c h1 h2 h3).2 h4⟩

theorem intCast_f2 (z : Int) : (z : F2) ≠ 0 ↔ z % 2 = 1 := by
  have h2 : ((2 : Int) : F2) = 0 := by decide
  have e : (z : F2) = ((z % 2 : Int) : F2) := by
    conv => lhs; rw [← Int.mul_ediv_add_emod z 2]
    rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, h2]; grind
  rw [e]
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h | h <;> rw [h] <;> decide

/-- **The Hamming code has no unimodular lift.** Every integer matrix that reduces modulo 2 to the check matrix of the
`[7, 4, 3]` code has three columns with a determinant other than 0, 1 and -1. -/
theorem hamming_lift (A : Mat Int 3 7) (h : ∀ i j, (A i j : F2) = fanoMatrix F2 i j) :
    ∃ a b c, 2 ≤ (det3 A a b c).natAbs := by
  apply Classical.byContradiction
  intro hn
  have h1 : ∀ a b c, (det3 A a b c).natAbs ≤ 1 := fun a b c => Nat.le_of_not_lt fun h => hn ⟨a, b, c, h⟩
  have h2 : cast F2 A = fanoMatrix F2 := funext fun i => funext fun j => h i j
  have h3 : det3 (cast F2 A) 0 1 3 ≠ 0 := by rw [h2]; decide
  rw [cast_det3, intCast_unit (h1 _ _ _)] at h3
  have h4 : Represents (cast Rat A) fano := fun s => by
    rw [same_over_all_fields h1 ⟨0, 1, 3, by decide, by decide, by decide, h3⟩ Rat F2 s, h2]
    exact fano_columns s
  exact rat_two_ne_zero (fano_two h4)

/-- The check matrix itself, read over the integers, has the determinant -2 on the line `{2, 4, 5}`. -/
theorem fano_det : det3 (fun i j => if (j.val + 1) / 2 ^ i.val % 2 = 1 then 1 else 0 : Mat Int 3 7) 2 4 5 = -2 := by decide
end Integers

/-! ### Odd cycles -/

section Cycle
variable {K : Type} [Field K]

/-- The incidence matrix of a cycle with `m + 1` edges: row `i` has the entry 1 at `i` and at `i + 1`. -/
def cycle (K : Type) [Field K] (m : Nat) : Mat K (m + 1) (m + 1) := fun i => unit i + unit (i + 1)

theorem cycle_mv {m : Nat} (x : Vec K (m + 1)) (i : Fin (m + 1)) : mv (cycle K m) x i = x i + x (i + 1) := by
  show dot (unit i + unit (i + 1)) x = _
  rw [add_dot, unit_dot, unit_dot]

/-- The signs `1, -1, 1, ...` -/
def alternating (K : Type) [Field K] (j : Nat) : K := if j % 2 = 0 then 1 else -1

theorem alternating_succ (j : Nat) : alternating K (j + 1) = -alternating K j := by
  unfold alternating
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]; grind

/-- **An odd cycle is independent iff `2 ≠ 0`, an even cycle never is.** So the columns of an odd cycle distinguish the
field with two elements from the rational numbers. -/
theorem cycle_injective_iff (m : Nat) : Injective (cycle K m) ↔ (m + 1) % 2 = 1 ∧ (2 : K) ≠ 0 := by
  have last : (Fin.last m) + 1 = (0 : Fin (m + 1)) := by
    refine Fin.ext ?_
    rw [Fin.val_add_one]; simp
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    -- the alternating vector is a relation if the length is even, and if 2 = 0
    have h1 : alternating K m + 1 = 0 := by
      unfold alternating
      by_cases hm : m % 2 = 0
      · rw [ite_eq_left hm]
        have : (2 : K) = 0 := Classical.byContradiction fun h2 => hn ⟨by omega, h2⟩
        grind
      · rw [ite_eq_right hm]; grind
    have h2 := h (fun i => alternating K i.val) (funext fun i => by
      rw [cycle_mv, zero_at]
      by_cases hi : i.val < m
      · have : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (by exact hi)
        rw [this, alternating_succ]; grind
      · have : i = Fin.last m := Fin.ext (by have := i.isLt; show i.val = m; omega)
        rw [this, last]; exact h1)
    exact one_ne_zero (K := K) (congrFun h2 0)
  · rintro ⟨hm, h2⟩ x hx
    have step : ∀ i, x i + x (i + 1) = 0 := fun i => by rw [← cycle_mv]; exact congrFun hx i
    have h1 : ∀ j (hj : j < m + 1), x ⟨j, hj⟩ = alternating K j * x 0 := by
      intro j
      induction j with
      | zero => intro _; show x 0 = (1 : K) * x 0; grind
      | succ j ih =>
        intro hj
        have h3 := step ⟨j, by omega⟩
        have : (⟨j, by omega⟩ : Fin (m + 1)) + 1 = ⟨j + 1, hj⟩ :=
          Fin.ext (Fin.val_add_one_of_lt (show (⟨j, by omega⟩ : Fin (m + 1)).val < m by show j < m; omega))
        rw [this, ih (by omega)] at h3
        rw [alternating_succ]; grind
    have h3 := step (Fin.last m)
    rw [last, show x (Fin.last m) = alternating K m * x 0 from h1 m (by omega)] at h3
    have h4 : alternating K m = 1 := ite_eq_left (by omega)
    have h5 : x 0 = 0 := by rw [h4] at h3; grind
    funext i
    show x i = 0
    rw [show x i = alternating K i.val * x 0 from h1 i.val i.isLt, h5]; grind

/-- The integer incidence matrix of a cycle. -/
def cycleInt (m : Nat) : Mat Int (m + 1) (m + 1) := fun i j => (if i = j then 1 else 0) + if i + 1 = j then 1 else 0

/-- The determinants for the lengths 3, 4, 5 and 6: 2 for odd cycles and 0 for even ones. -/
theorem cycle_dets : det (cycleInt 2) = 2 ∧ det (cycleInt 3) = 0 ∧ det (cycleInt 4) = 2 ∧ det (cycleInt 5) = 0 := by
  decide +kernel
end Cycle

/-! ### A regular example: the graph with four vertices and all six edges -/

/-- Edges from a base vertex to three others, and the differences of the ends of the other three. -/
def k4 (K : Type) [Field K] : Mat K 3 6 := fun i j =>
  if j.val < 3 then (if i.val = j.val then 1 else 0)
  else if j.val + i.val = 5 then 0 else if i.val = 0 ∨ (i.val = 1 ∧ j.val = 5) then 1 else -1

/-- The binary and the ternary columns have the same independent sets, so the matroid of this graph is regular. -/
theorem k4_regular : Regular (columnMatroid (k4 F2)) := by
  refine regular_iff.2 ⟨⟨3, k4 F2, fun s => Iff.rfl⟩, ⟨3, k4 F3, ?_⟩⟩
  have : ∀ s, IndepCols (k4 F2) s ↔ IndepCols (k4 F3) s := by decide +kernel
  exact this

end CodingHomology
