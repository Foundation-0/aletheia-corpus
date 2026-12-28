import CodingHomology.Toric
/-
The graph of a check matrix: checks on one side, places on the other, and an edge for every entry 1. Short cycles, and
what they do to a decoder that flips every place at which most checks fail.
-/
namespace CodingHomology

section Overlap
variable {m n : Nat}

/-- An entry as a natural number, 0 or 1. -/
def bit (a : F2) : Nat := if a = 0 then 0 else 1

theorem bit_le (a : F2) : bit a ≤ 1 := by unfold bit; split <;> omega
theorem bit_mul_eq_one {a b : F2} : bit a * bit b = 1 ↔ a ≠ 0 ∧ b ≠ 0 := by
  unfold bit; split <;> split <;> simp_all
theorem bit_mul_le (a b : F2) : bit a * bit b ≤ 1 := Nat.mul_le_mul (bit_le a) (bit_le b)

/-- Entry `(i, j)` of `H Hᵀ` over the integers: the number of places that two checks have in common. -/
def overlap (x y : Vec F2 n) : Nat := sum fun k => bit (x k) * bit (y k)

/-- Two terms of a sum of numbers 0 and 1. -/
theorem two_ones {f : Fin n → Nat} (hf : ∀ i, f i ≤ 1) (h : 2 ≤ sum f) : ∃ a b, a ≠ b ∧ f a = 1 ∧ f b = 1 := by
  induction n with
  | zero => simp only [sum] at h; omega
  | succ n ih =>
    simp only [sum] at h
    have h0 := hf 0
    by_cases h1 : 2 ≤ sum fun i => f i.succ
    · obtain ⟨a, b, hab, ha, hb⟩ := ih (fun i => hf i.succ) h1
      exact ⟨a.succ, b.succ, fun e => hab (Fin.succ_inj.1 e), ha, hb⟩
    · have h2 : ∃ i : Fin n, f i.succ ≠ 0 := Classical.byContradiction fun hn => by
        have := sum_eq_zero.2 fun i : Fin n => Classical.byContradiction fun hi => hn ⟨i, hi⟩
        omega
      obtain ⟨i, hi⟩ := h2
      have := hf i.succ
      exact ⟨0, i.succ, (Fin.succ_ne_zero i).symm, by omega, by omega⟩

/-- Two checks and two places with all four edges, a cycle of length 4. -/
def FourCycle (H : Mat F2 m n) (i j : Fin m) (a b : Fin n) : Prop :=
  i ≠ j ∧ a ≠ b ∧ H i a ≠ 0 ∧ H i b ≠ 0 ∧ H j a ≠ 0 ∧ H j b ≠ 0

instance (H : Mat F2 m n) (i j : Fin m) (a b : Fin n) : Decidable (FourCycle H i j a b) := by
  unfold FourCycle; infer_instance

/-- **Two checks lie on a 4-cycle iff they share at least two places**, that is `(H Hᵀ) i j ≥ 2`. -/
theorem fourCycle_iff (H : Mat F2 m n) {i j : Fin m} (hij : i ≠ j) :
    (∃ a b, FourCycle H i j a b) ↔ 2 ≤ overlap (H i) (H j) := by
  constructor
  · rintro ⟨a, b, _, hab, h1, h2, h3, h4⟩
    have := two_terms_le_sum (fun k => bit (H i k) * bit (H j k)) hab
    rw [bit_mul_eq_one.2 ⟨h1, h3⟩, bit_mul_eq_one.2 ⟨h2, h4⟩] at this
    exact this
  · intro h
    obtain ⟨a, b, hab, ha, hb⟩ := two_ones (fun k => bit_mul_le _ _) h
    have ha := bit_mul_eq_one.1 ha
    have hb := bit_mul_eq_one.1 hb
    exact ⟨a, b, hij, hab, ha.1, hb.1, ha.2, hb.2⟩

/-- A cycle through `l` checks and `l` places, of length `2 l`. -/
def TannerCycle (H : Mat F2 m n) (l : Nat) : Prop :=
  ∃ (c : Fin l → Fin m) (p : Fin l → Fin n), (∀ i j, c i = c j → i = j) ∧ (∀ i j, p i = p j → i = j) ∧
    ∀ i : Fin l, H (c i) (p i) ≠ 0 ∧ H (c ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) (p i) ≠ 0

/-- No cycle is shorter than `g`. All cycles of the graph have even length at least 4. -/
def GirthGe (H : Mat F2 m n) (g : Nat) : Prop := ∀ l, 2 ≤ l → 2 * l < g → ¬ TannerCycle H l

/-- **Girth at least 6** means that no two checks share more than one place. -/
theorem girth_six_iff (H : Mat F2 m n) : GirthGe H 6 ↔ ∀ i j, i ≠ j → overlap (H i) (H j) ≤ 1 := by
  constructor
  · intro h i j hij
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨a, b, _, hab, h1, h2, h3, h4⟩ := (fourCycle_iff H hij).2 hlt
    refine h 2 (by omega) (by omega) ⟨fun k => if k.val = 0 then i else j, fun k => if k.val = 0 then a else b, ?_, ?_, ?_⟩
    · intro x y e
      have := x.isLt; have := y.isLt
      apply Fin.ext
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> simp only [hx, hy, ite_true, ite_false] at e <;>
        first | omega | exact absurd e hij | exact absurd e.symm hij
    · intro x y e
      have := x.isLt; have := y.isLt
      apply Fin.ext
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> simp only [hx, hy, ite_true, ite_false] at e <;>
        first | omega | exact absurd e hab | exact absurd e.symm hab
    · intro x
      have := x.isLt
      by_cases hx : x.val = 0
      · simp only [hx]; exact ⟨h1, h3⟩
      · have : x.val = 1 := by omega
        simp only [this]; exact ⟨h4, h2⟩
  · intro h l h1 h2 ⟨c, p, hc, hp, he⟩
    obtain rfl : l = 2 := by omega
    have e0 := he 0
    have e1 := he 1
    have h01 : c 0 ≠ c 1 := fun e => absurd (hc _ _ e) (by decide)
    have := (fourCycle_iff H h01).1 ⟨p 0, p 1, h01, fun e => absurd (hp _ _ e) (by decide), e0.1, e1.2, e0.2, e1.1⟩
    have := h _ _ h01
    omega

/-- Without 4-cycles two different columns share at most one check. -/
theorem columns_overlap {H : Mat F2 m n} (h : GirthGe H 6) {a b : Fin n} (hab : a ≠ b) : overlap (tr H a) (tr H b) ≤ 1 := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨i, j, _, hij, h1, h2, h3, h4⟩ := (fourCycle_iff (tr H) hab).2 hlt
  have := (fourCycle_iff H hij).1 ⟨a, b, hij, hab, h1, h3, h2, h4⟩
  have := (girth_six_iff H).1 h i j hij
  omega
end Overlap

/-! ### Flipping bits by majority -/

section Flip
variable {m n : Nat}

/-- The number of checks at place `j`. -/
def degree (H : Mat F2 m n) (j : Fin n) : Nat := wt (tr H j)

/-- The number of failing checks at place `j` when the word is `y`. -/
def failing (H : Mat F2 m n) (y : Vec F2 n) (j : Fin n) : Nat := overlap (tr H j) (mv H y)

/-- One round of the greedy decoder: flip each place at which more than half of the checks fail. -/
def flip (H : Mat F2 m n) (y : Vec F2 n) : Vec F2 n := fun j => if degree H j < 2 * failing H y j then y j + 1 else y j

/-- Some check fails, and no place is flipped. -/
def Stalled (H : Mat F2 m n) (y : Vec F2 n) : Prop := mv H y ≠ 0 ∧ flip H y = y

instance (H : Mat F2 m n) (y : Vec F2 n) : Decidable (Stalled H y) := by unfold Stalled; infer_instance

/-- The decoder acts on the error alone: adding a code word changes nothing. -/
theorem flip_add_word (H : Mat F2 m n) {c : Vec F2 n} (hc : Ker H c) (e : Vec F2 n) : flip H (c + e) = c + flip H e := by
  have hc : mv H c = 0 := hc
  have h : mv H (c + e) = mv H e := by rw [mv_add, hc, vec_zero_add]
  funext j
  have h1 : failing H (c + e) j = failing H e j := by unfold failing; rw [h]
  show (if degree H j < 2 * failing H (c + e) j then c j + e j + 1 else c j + e j)
    = c j + if degree H j < 2 * failing H e j then e j + 1 else e j
  rw [h1]
  split
  · grind
  · rfl

theorem stalled_iff (H : Mat F2 m n) (y : Vec F2 n) : Stalled H y ↔ mv H y ≠ 0 ∧ ∀ j, 2 * failing H y j ≤ degree H j := by
  unfold Stalled
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h => funext fun j => ite_eq_right (by have := h j; omega)⟩
  apply Nat.le_of_not_lt
  intro hlt
  have := congrFun h j
  unfold flip at this
  rw [ite_eq_left hlt] at this
  have h1 : (1 : F2) = 0 := by grind
  exact absurd h1 (by decide)

/-- The checks at place `j` whose result differs from the entry `e j`. -/
def misleading (H : Mat F2 m n) (e : Vec F2 n) (j : Fin n) : Nat := sum fun i => bit (H i j) * bit (mv H e i - e j)

/-- The number of errors at other places. -/
def others (e : Vec F2 n) (j : Fin n) : Nat := sum fun k => if k = j then 0 else bit (e k)

theorem others_add (e : Vec F2 n) (j : Fin n) : others e j + bit (e j) = wt e := by
  have h : wt e = sum fun k => (if k = j then 0 else bit (e k)) + if k = j then bit (e k) else 0 :=
    sum_congr fun k => by show bit (e k) = _; split <;> omega
  rw [h, sum_add, sum_single j (fun k => if k = j then bit (e k) else 0) fun k hk => ite_eq_right hk, ite_eq_left rfl]
  rfl

/-- **Each error misleads at most one check at every other place**, if there are no 4-cycles. -/
theorem misleading_le {H : Mat F2 m n} (h : GirthGe H 6) (e : Vec F2 n) (j : Fin n) : misleading H e j ≤ others e j := by
  -- a misleading check contains another error
  have h1 : ∀ i, bit (H i j) * bit (mv H e i - e j)
      ≤ sum fun k => if k = j then 0 else bit (e k) * (bit (H i j) * bit (H i k)) := by
    intro i
    by_cases h0 : bit (H i j) * bit (mv H e i - e j) = 0
    · omega
    · have h2 := bit_mul_eq_one.1 (show bit (H i j) * bit (mv H e i - e j) = 1 by have := bit_mul_le (H i j) (mv H e i - e j); omega)
      have h3 : ∃ k, k ≠ j ∧ H i k * e k ≠ 0 := Classical.byContradiction fun hn => by
        have h4 : mv H e i = H i j * e j :=
          sum_single j (fun k => H i k * e k) fun k hk => Classical.byContradiction fun h5 => hn ⟨k, hk, h5⟩
        rw [h4, F2.ne_zero.1 h2.1] at h2
        exact h2.2 (by grind)
      obtain ⟨k, hk, h4⟩ := h3
      have h5 : e k ≠ 0 := fun h => h4 (by rw [h]; grind)
      have h6 : H i k ≠ 0 := fun h => h4 (by rw [h]; grind)
      have h7 := term_le_sum (fun k => if k = j then 0 else bit (e k) * (bit (H i j) * bit (H i k))) k
      rw [ite_eq_right hk, bit_mul_eq_one.2 ⟨h2.1, h6⟩, show bit (e k) = 1 from ite_eq_right h5] at h7
      have := bit_mul_le (H i j) (mv H e i - e j)
      omega
  refine Nat.le_trans (sum_le h1) ?_
  rw [sum_comm]
  refine sum_le fun k => ?_
  by_cases hk : k = j
  · simp only [hk, ite_true, sum_zero]; omega
  · simp only [hk, ite_false]
    rw [sum_mul_left]
    have := columns_overlap h fun e => hk (Eq.symm e)
    exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by omega)

theorem failing_zero {H : Mat F2 m n} {e : Vec F2 n} {j : Fin n} (h : e j = 0) : failing H e j = misleading H e j :=
  sum_congr fun i => by rw [h, show mv H e i - 0 = mv H e i by grind]; rfl

theorem failing_one {H : Mat F2 m n} {e : Vec F2 n} {j : Fin n} (h : e j = 1) :
    failing H e j + misleading H e j = degree H j := by
  unfold failing misleading overlap degree
  rw [← sum_add]
  refine sum_congr fun i => ?_
  show bit (H i j) * bit (mv H e i) + bit (H i j) * bit (mv H e i - e j) = bit (H i j)
  have : ∀ a : F2, bit a + bit (a - 1) = 1 := fun a => by rcases F2.cases a with e | e <;> subst e <;> decide
  rw [h, ← Nat.mul_add, this, Nat.mul_one]

/-- **Recovery in one round.** If the graph has girth at least 6 and every place lies in at least `2 t` checks, one round
of flipping removes every error of weight at most `t`. -/
theorem one_round {H : Mat F2 m n} (h : GirthGe H 6) {t : Nat} (hd : ∀ j, 2 * t ≤ degree H j) {e : Vec F2 n}
    (he : wt e ≤ t) : flip H e = 0 := by
  funext j
  have h1 := misleading_le h e j
  have h2 := others_add e j
  have h3 := hd j
  unfold flip
  rcases F2.cases (e j) with h0 | h0
  · have := failing_zero (H := H) h0
    rw [ite_eq_right (by omega), h0]; rfl
  · have := failing_one (H := H) h0
    rw [h0] at h2
    have h4 : bit 1 = 1 := by decide
    rw [ite_eq_left (by omega), h0]; exact (by decide : (1 + 1 : F2) = 0)

/-- The same for received words: the round returns the word that was sent. -/
theorem one_round_word {H : Mat F2 m n} (h : GirthGe H 6) {t : Nat} (hd : ∀ j, 2 * t ≤ degree H j) {c e : Vec F2 n}
    (hc : Ker H c) (he : wt e ≤ t) : flip H (c + e) = c := by
  rw [flip_add_word H hc, one_round h hd he, vec_add_zero]

/-- **A stall needs a 4-cycle.** If an error of weight at most `t` stalls the decoder although every place lies in at
least `2 t` checks, two checks share two places. -/
theorem stall_needs_cycle {H : Mat F2 m n} {t : Nat} (hd : ∀ j, 2 * t ≤ degree H j) {e : Vec F2 n} (he : wt e ≤ t)
    (hs : Stalled H e) : ∃ i j, i ≠ j ∧ 2 ≤ overlap (H i) (H j) := by
  apply Classical.byContradiction
  intro hn
  have h : GirthGe H 6 := (girth_six_iff H).2 fun i j hij => Nat.le_of_not_lt fun h => hn ⟨i, j, hij, h⟩
  have h1 := one_round h hd he
  rw [hs.2] at h1
  exact hs.1 (by rw [h1, mv_zero])

/-- **Distance from the graph.** With girth at least 6 and at least `g` checks at every place, every nonzero word has
weight at least `g + 1`. -/
theorem distance_from_degree {H : Mat F2 m n} (h : GirthGe H 6) {g : Nat} (hd : ∀ j, g ≤ degree H j) :
    DistGe (Ker H) (g + 1) := by
  intro c hc h0
  obtain ⟨j, hj⟩ := exists_entry h0
  have hj := F2.ne_zero.1 hj
  have h1 := misleading_le h c j
  have h2 := others_add c j
  have h3 := failing_one (H := H) hj
  have hc : mv H c = 0 := hc
  have h4 : failing H c j = 0 := sum_eq_zero.2 fun i => by
    rw [hc]; show bit _ * bit 0 = 0; rw [show bit 0 = 0 from rfl, Nat.mul_zero]
  have h5 : bit 1 = 1 := by decide
  rw [hj, h5] at h2
  have := hd j
  omega
end Flip

/-! ### Stopping sets -/

/-- A set of places such that every check that touches it touches it at least twice. -/
def Stopping {m n : Nat} (H : Mat F2 m n) (s : Vec F2 n) : Prop := ∀ i, overlap (H i) s ≠ 1

/-- The support of a code word is a stopping set. -/
theorem word_stopping {m n : Nat} {H : Mat F2 m n} {c : Vec F2 n} (hc : Ker H c) : Stopping H c := by
  intro i h
  -- exactly one common place would make the check fail
  obtain ⟨a, ha⟩ : ∃ a, bit (H i a) * bit (c a) ≠ 0 := Classical.byContradiction fun hn => by
    have := sum_eq_zero.2 fun k => Classical.byContradiction fun hk => hn ⟨k, hk⟩
    unfold overlap at h; omega
  have ha1 : bit (H i a) * bit (c a) = 1 := by have := bit_mul_le (H i a) (c a); omega
  have h1 : mv H c i = H i a * c a := sum_single a (fun k => H i k * c k) fun k hk => Classical.byContradiction fun h2 => by
    have h3 : H i k ≠ 0 := fun h => h2 (by rw [h]; grind)
    have h4 : c k ≠ 0 := fun h => h2 (by rw [h]; grind)
    have := two_terms_le_sum (fun k => bit (H i k) * bit (c k)) hk
    rw [ha1, bit_mul_eq_one.2 ⟨h3, h4⟩] at this
    unfold overlap at h; omega
  have ha := bit_mul_eq_one.1 ha1
  have hc := congrFun hc i
  rw [h1, F2.ne_zero.1 ha.1, F2.ne_zero.1 ha.2] at hc
  have hc : (1 * 1 : F2) = 0 := hc
  exact absurd hc (by decide)

end CodingHomology
