import Conjectures.DukesSignedInvolutions.Recurrence

/-!
# Coefficients, their recurrence, and the centering induction

`coef n p i` is the number of signed involutions of rank `n`, sign parity `p` and
length `i`, extended by zero to negative `i`.  `centered_step` propagates the
sign condition on the differences `coef n p (i+2) - coef n p i` from two consecutive
ranks, given the inequalities in the window `|2(i+1) - n(n-1)| ≤ 4n`.
-/

namespace DukesSignedInvolutions

open Finset Polynomial

noncomputable def coef (n p : ℕ) (i : ℤ) : ℕ := if i < 0 then 0 else freq n p i.toNat

lemma coef_natCast (n p k : ℕ) : coef n p (k : ℤ) = freq n p k := by
  simp [coef]

/-! ### Generating functions and coefficients -/

lemma lenD_le {n : ℕ} (w : Window n) : lenD w ≤ n * (n-1) := by
  rw [lenD_eq_sum]
  have h1 : ∀ i j, pairW w i j + pairW w j i ≤ if i = j then 0 else 2 := by
    intro i j
    unfold pairW
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ite_true, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne]
      split_ifs <;> omega
    · subst h; simp
    · simp only [h, ite_true, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne']
      split_ifs <;> omega
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else 2) = 2 * (n * (n-1)) := by
    have : ∀ i : Fin n, ∑ j : Fin n, (if i = j then 0 else 2) = 2 * (n - 1) := by
      intro i
      rw [sum_ite, sum_const_zero, zero_add, sum_const, filter_ne, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h3 : (∑ i, ∑ j, pairW w i j) + (∑ i, ∑ j, pairW w j i) ≤ 2 * (n * (n-1)) := by
    rw [← h2, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => h1 i j
  rw [sum_comm (f := fun i j => pairW w j i)] at h3
  omega

open Classical in
lemma freq_eq_card (n p k : ℕ) : freq n p k = ((sect n p).filter fun w => lenD w = k).card := by
  unfold freq sect
  rw [filter_filter]
  exact congrArg card (filter_congr fun w _ => by rw [and_assoc])

open Classical in
lemma gf_eq_sum {R : Type*} [CommSemiring R] (n p : ℕ) (x : R) :
    gf n p x = ∑ k ∈ range (n*(n-1)+1), (freq n p k : R) * x ^ k := by
  unfold gf
  rw [← sum_fiberwise_of_maps_to (g := lenD) (t := range (n*(n-1)+1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [freq_eq_card, sum_congr rfl (g := fun _ => x ^ k)
      (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const, nsmul_eq_mul]
  · intro w _
    have := lenD_le w
    exact mem_range.mpr (by omega)

lemma freq_eq_zero {n p k : ℕ} (h : n*(n-1) < k) : freq n p k = 0 := by
  rw [freq_eq_card, card_eq_zero, filter_eq_empty_iff]
  intro w _ e
  have := lenD_le w
  omega

open Classical in
lemma coeff_gf (n p k : ℕ) : (gf n p (X : ℕ[X])).coeff k = freq n p k := by
  unfold gf
  rw [finsetSum_coeff, freq_eq_card, card_filter]
  exact sum_congr rfl fun w _ => by rw [coeff_X_pow]; simp only [eq_comm]

lemma coeff_X_pow_mul_gf (n p s k : ℕ) :
    (X ^ s * gf n p (X : ℕ[X])).coeff k = coef n p ((k:ℤ) - s) := by
  rw [coeff_X_pow_mul']
  unfold coef
  by_cases h : s ≤ k
  · rw [ite_eq_left h, ite_eq_right (by omega), coeff_gf]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_left (by omega)]

lemma coef_rec (n p : ℕ) (hp : p < 2) (i : ℤ) :
    coef (n+2) p i = coef (n+1) p i + coef (n+1) (1-p) (i - (2*n+2 : ℕ)) +
      ∑ r : Fin (n+1), (coef n p (i - (2*(n - r.val)+1 : ℕ)) +
        coef n p (i - (2*(n - r.val)+1 + 4*r.val : ℕ))) := by
  by_cases hi : i < 0
  · have h : ∀ (m q : ℕ) (s : ℕ), coef m q (i - s) = 0 := fun m q s => by
      unfold coef; rw [ite_eq_left (by omega)]
    have h0 : ∀ m q : ℕ, coef m q i = 0 := fun m q => by unfold coef; rw [ite_eq_left hi]
    simp only [h, h0, sum_const_zero, add_zero]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coef_natCast, coef_natCast, ← coeff_gf, gf_rec n p hp, coeff_add, coeff_add, coeff_gf,
    coeff_X_pow_mul_gf, sum_mul, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [add_mul, coeff_add, coeff_X_pow_mul_gf, coeff_X_pow_mul_gf]

/-! ### The centering induction -/

/-- The differences in steps of two have the sign of the distance to the centre. -/
def Centered (n : ℕ) : Prop :=
  ∀ p < 2, ∀ i : ℤ,
    (2*(i+1) < (n:ℤ)*(n-1) → coef n p i ≤ coef n p (i+2)) ∧
    ((n:ℤ)*(n-1) < 2*(i+1) → coef n p (i+2) ≤ coef n p i)

/-- The inequalities that the induction does not give, at rank `n`. -/
def WindowIneq (n : ℕ) : Prop :=
  ∀ p < 2, ∀ i : ℤ, |2*(i+1) - (n:ℤ)*(n-1)| ≤ 4*n →
    (2*(i+1) < (n:ℤ)*(n-1) → coef n p i ≤ coef n p (i+2)) ∧
    ((n:ℤ)*(n-1) < 2*(i+1) → coef n p (i+2) ≤ coef n p i)

lemma centered_step {n : ℕ} (h0 : Centered n) (h1 : Centered (n+1)) (hw : WindowIneq (n+2)) :
    Centered (n+2) := by
  intro p hp i
  by_cases hi : |2*(i+1) - ((n+2 : ℕ):ℤ)*((n+2 : ℕ)-1)| ≤ 4*(n+2 : ℕ)
  · exact hw p hp i hi
  rw [not_le, lt_abs] at hi
  have hn : (0:ℤ) ≤ n := Int.natCast_nonneg n
  push_cast at hi ⊢
  have shift : ∀ s : ℕ, ∀ j : ℤ, j + 2 - s = (j - s) + 2 := fun s j => by ring
  constructor
  · intro hlt
    have hlo : 2*(i+1) - ((n:ℤ)+2)*((n:ℤ)+2-1) < -(4*((n:ℤ)+2)) := by
      rcases hi with hi | hi <;> nlinarith
    rw [coef_rec n p hp i, coef_rec n p hp (i+2)]
    refine add_le_add (add_le_add ?_ ?_) (sum_le_sum fun r _ => add_le_add ?_ ?_)
    · exact (h1 p hp i).1 (by push_cast; nlinarith)
    · rw [shift]; exact (h1 (1-p) (by omega) _).1 (by push_cast; nlinarith)
    · rw [shift]; exact (h0 p hp _).1 (by
        have : (0:ℤ) ≤ (2*(n - r.val)+1 : ℕ) := Int.natCast_nonneg _
        nlinarith)
    · rw [shift]; exact (h0 p hp _).1 (by
        have : (0:ℤ) ≤ (2*(n - r.val)+1 + 4*r.val : ℕ) := Int.natCast_nonneg _
        nlinarith)
  · intro hlt
    have hhi : 4*((n:ℤ)+2) < 2*(i+1) - ((n:ℤ)+2)*((n:ℤ)+2-1) := by
      rcases hi with hi | hi <;> nlinarith
    have hs : ∀ r : Fin (n+1), ((2*(n - r.val)+1 : ℕ) : ℤ) ≤ 4*n+1 ∧
        ((2*(n - r.val)+1 + 4*r.val : ℕ) : ℤ) ≤ 4*n+1 := by
      intro r; have := r.isLt; omega
    rw [coef_rec n p hp i, coef_rec n p hp (i+2)]
    refine add_le_add (add_le_add ?_ ?_) (sum_le_sum fun r _ => add_le_add ?_ ?_)
    · exact (h1 p hp i).2 (by push_cast; nlinarith)
    · rw [shift]; exact (h1 (1-p) (by omega) _).2 (by push_cast; nlinarith)
    · rw [shift]; exact (h0 p hp _).2 (by have := (hs r).1; nlinarith)
    · rw [shift]; exact (h0 p hp _).2 (by have := (hs r).2; nlinarith)

/-- A centred profile is unimodal. -/
lemma oneMode_of_centered {n p q : ℕ} (h : Centered n) (hp : p < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  have key : ∀ j : ℕ,
      (4*j+2*q+2 < n*(n-1) → freq n p (2*j+q) ≤ freq n p (2*(j+1)+q)) ∧
      (n*(n-1) < 4*j+2*q+2 → freq n p (2*(j+1)+q) ≤ freq n p (2*j+q)) := by
    intro j
    have e1 : ((2*j+q : ℕ) : ℤ) + 2 = ((2*(j+1)+q : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((n*(n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
      rcases n with _ | n
      · simp
      · push_cast; ring
    have h' := h p hp ((2*j+q : ℕ) : ℤ)
    rw [e1, coef_natCast, coef_natCast, ← e2] at h'
    exact ⟨fun hj => h'.1 (by omega), fun hj => h'.2 (by omega)⟩
  have hex : ∃ m, n*(n-1) ≤ 4*m+2*q+2 := ⟨n*(n-1), by omega⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, 4*j+2*q+2 < n*(n-1) := fun j hj =>
    not_le.mp (Nat.find_min hex hj)
  generalize Nat.find hex = m at hspec hmin
  have hafter : ∀ j, m < j → freq n p (2*(j+1)+q) ≤ freq n p (2*j+q) := fun j hj =>
    (key j).2 (by omega)
  by_cases hm : freq n p (2*m+q) ≤ freq n p (2*(m+1)+q)
  · refine ⟨m+1, fun j hj => ?_, fun j hj => hafter j (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (key j).1 (hmin j hj)
    · exact hm
  · refine ⟨m, fun j hj => (key j).1 (hmin j hj), fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact (not_le.mp hm).le
    · exact hafter j hj

/-- The goal follows from a finite check and the window inequalities from rank `N₀` on. -/
theorem both_parities_of_window (N₀ : ℕ) (hN : 16 ≤ N₀)
    (hsmall : ∀ n p q, 4 ≤ n → n < 14 → p < 2 → q < 2 → oneMode (fun j => freq n p (2*j+q)))
    (hfin : ∀ n, 14 ≤ n → n < N₀ → Centered n)
    (hwin : ∀ n, N₀ ≤ n → WindowIneq n)
    (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  rcases lt_or_ge n 14 with h14 | h14
  · exact hsmall n p q hn h14 hp hq
  have hc : ∀ m, 14 ≤ m → Centered m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases lt_or_ge m N₀ with h | h
      · exact hfin m hm h
      obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      exact centered_step (ih k (by omega) (by omega)) (ih (k+1) (by omega) (by omega)) (hwin _ h)
  exact oneMode_of_centered (hc n h14) hp

end DukesSignedInvolutions
