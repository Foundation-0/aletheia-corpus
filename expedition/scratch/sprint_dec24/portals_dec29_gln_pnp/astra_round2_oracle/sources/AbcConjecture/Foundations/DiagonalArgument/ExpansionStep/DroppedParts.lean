module

public import AbcConjecture.Foundations.DiagonalArgument.WeightAlgebraDigits

@[expose] public section

namespace AbcFoundations.Diagonal.ExpansionStep
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma dvd2_mono (h : TwoPowDvd k a) (hk : k' ≤ k) : TwoPowDvd k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma dvd2_zero : TwoPowDvd k 0 := ⟨0, by simp⟩

lemma dvd2_add (h : TwoPowDvd k a) (h' : TwoPowDvd k b) : TwoPowDvd k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma dvd2_sub (h : TwoPowDvd k a) (h' : TwoPowDvd k b) : TwoPowDvd k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma dvd2_mul (h : TwoPowDvd k a) (h' : TwoPowDvd k' b) : TwoPowDvd (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma dvd2_ind (p : Prop) : TwoPowDvd 0 (ind p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma dvd2_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, TwoPowDvd k (f j)) : TwoPowDvd k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => dvd2_add) dvd2_zero h

lemma dvd2_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, TwoPowDvd (k j) (f j)) :
    TwoPowDvd (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact dvd2_mul (h j) ih
end

lemma ev_ind (p : Prop) : ev (ind p) = ind p := by
  by_cases hp : p
  · simpa [hp] using ev_intCast 1
  · simpa [hp] using ev_intCast 0

lemma ev_prod {ι : Type} (s : Finset ι) (f : ι → WeightRing) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using ev_intCast 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, ev_mul, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_useState {K : Type} [AddCommMonoid K] (f : UseState → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_by_E (w : (U → Bool) → ℚ) (g : U → UseState → ℚ) :
    ∑ st : U → UseState, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, ind (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_useState, sum_useState]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_pi_prod, prod_mul_distrib, prod_ind, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_ind']

lemma abs_sum_many_false_le {e : ℕ} (g : U → UseState → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → UseState, ind (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := sum_by_E (fun S => ind (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have hterm : ∀ S : U → Bool, |ind (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [ind_neg hσ, zero_mul, abs_zero]; positivity
    rw [ind_pos hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => hterm S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma twoPowDvd_prod_of_many_true {b ζ : ℕ} (g : U → UseState → ℚ) (hI : ∀ u, TwoPowDvd 0 (∑ t, g u t))
    (hE : ∀ u, TwoPowDvd (-b) (g u (some false))) (hZ : ∀ u, TwoPowDvd ζ (g u (some true))) (st : U → UseState)
    (hσ : σ < #{u | st u = some true}) : TwoPowDvd (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, TwoPowDvd (-b) (g u none) := fun u => by
    have := dvd2_sub (dvd2_mono (hI u) (by omega)) (dvd2_add (dvd2_mono (hZ u) (by omega)) (hE u))
    rwa [sum_useState, add_sub_cancel_right] at this
  have hfac : ∀ u, TwoPowDvd ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact dvd2_mono (hZ u) (by simp)
  refine dvd2_mono (dvd2_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma one_eq_ind_add (n : Bool → ℕ) :
    (1 : ℚ) = ind (∀ b, n b ≤ σ) + ind (σ < n false) + ind (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end AbcFoundations.Diagonal.ExpansionStep
