import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

namespace HasWeightedDegreeLE
variable {K : Type} [Field K] {a : ℕ}

theorem zero (n : ℤ) : HasWeightedDegreeLE a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a m v) :
    HasWeightedDegreeLE a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := by simpa using hx
  have h1 := hu x.1 (left_ne_zero_of_mul hx0)
  have h2 := hv x.2 (right_ne_zero_of_mul hx0)
  have hak : (a : ℤ) * k = a * x.1 + a * x.2 := by rw [← hxk]; push_cast; ring
  have hnn : 0 ≤ n + m - a * k := by
    have : (0 : ℤ) ≤ (u.coeff x.1).natDegree := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (v.coeff x.2).natDegree := Nat.cast_nonneg _
    linarith
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k := Int.toNat_of_nonneg hnn
  have hle : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree ≤
      (n + m - a * k).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have hyk : y.1 + y.2 = k := by simpa using hy
    by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
    · rw [hy0, natDegree_zero]; exact Nat.zero_le _
    · have g1 := hu y.1 (left_ne_zero_of_mul hy0)
      have g2 := hv y.2 (right_ne_zero_of_mul hy0)
      have hak' : (a : ℤ) * k = a * y.1 + a * y.2 := by rw [← hyk]; push_cast; ring
      have hm := natDegree_mul_le (p := u.coeff y.1) (q := v.coeff y.2)
      have hm' : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤
          (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast hm
      have : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤ (n + m - a * k).toNat := by
        rw [hB]; linarith
      exact_mod_cast this
  have : ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
      (n + m - a * k).toNat := by exact_mod_cast hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a n v) : HasWeightedDegreeLE a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact hv i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hu i hi
  have g1 := hu i h1
  have g2 := hv i h2
  have hm := natDegree_add_le (u.coeff i) (v.coeff i)
  rcases le_total (u.coeff i).natDegree (v.coeff i).natDegree with h | h
  · rw [max_eq_right h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by exact_mod_cast hm
    linarith
  · rw [max_eq_left h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast hm
    linarith

theorem neg {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a n (-u) := by
  intro i hi
  rw [coeff_neg, natDegree_neg]
  rw [coeff_neg, neg_ne_zero] at hi
  exact hu i hi

theorem sub {n : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a n v) : HasWeightedDegreeLE a n (u - v) := by
  rw [sub_eq_add_neg]; exact add hu (neg hv)

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a m u := by
  intro i hi
  have := hu i hi
  linarith

theorem coeff_innerDerivative_eq_derivative_coeff (u : K[X][X]) (i : ℕ) : (dt u).coeff i = derivative (u.coeff i) := by
  unfold dt
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [(by simpa using h : u.coeff i = 0), derivative_zero]

theorem weight_innerDerivative_le_sub_one {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a (n - 1) (dt u) := by
  intro i hi
  rw [coeff_innerDerivative_eq_derivative_coeff] at hi ⊢
  have hc : u.coeff i ≠ 0 := fun h => hi (by rw [h, derivative_zero])
  have g := hu i hc
  by_cases hd : (u.coeff i).natDegree = 0
  · exact absurd (derivative_of_natDegree_zero hd) hi
  · have hl := natDegree_derivative_lt hd
    have : ((derivative (u.coeff i)).natDegree : ℤ) + 1 ≤ (u.coeff i).natDegree := by
      exact_mod_cast hl
    linarith

theorem derivative_le {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have hC : ((i : K[X]) + 1) = C ((i : K) + 1) := by simp
  rw [hC] at hi ⊢
  have hc : u.coeff (i + 1) ≠ 0 := left_ne_zero_of_mul hi
  have g := hu (i + 1) hc
  have hm : ((u.coeff (i + 1) * C ((i : K) + 1)).natDegree : ℤ) ≤ (u.coeff (i + 1)).natDegree := by
    exact_mod_cast natDegree_mul_C_le _ _
  push_cast at g
  linarith

theorem C_mul_iff {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    HasWeightedDegreeLE a (n + h.natDegree) (C h * u) ↔ HasWeightedDegreeLE a n u := by
  constructor
  · intro H i hi
    have hm : (C h * u).coeff i ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero hh hi
    have g := H i hm
    rw [coeff_C_mul, natDegree_mul hh hi] at g
    push_cast at g
    linarith
  · intro H i hi
    rw [coeff_C_mul] at hi ⊢
    have hc : u.coeff i ≠ 0 := right_ne_zero_of_mul hi
    have g := H i hc
    rw [natDegree_mul hh hc]
    push_cast
    linarith

theorem monomial_le (j e : ℕ) : HasWeightedDegreeLE a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    rw [natDegree_X_pow]
    push_cast
    exact le_refl _
  · exact absurd rfl hi

theorem exists_div_mod {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : HasWeightedDegreeLE a (a * N) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → HasWeightedDegreeLE a n u →
      ∃ f r : K[X][X], HasWeightedDegreeLE a (n - a * N) f ∧ HasWeightedDegreeLE a n r ∧ r.degree < G.degree ∧ r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNk : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with hwdef
  have hwW : HasWeightedDegreeLE a (n - a * N) w := by
    intro i hi
    rw [hwdef, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have g := hu k hlc
      rw [Nat.cast_sub hNk]
      linarith
    · exact absurd rfl hi
  have hwG : HasWeightedDegreeLE a n (w * G) := by
    have := mul hwW hw
    rwa [sub_add_cancel] at this
  have hu'W : HasWeightedDegreeLE a n (u - w * G) := sub hu hwG
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, hwW, zero _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hG0
    · linear_combination (-1 : K[X][X]) * hu'
  have hdeg : (w * G).degree = u.degree := by
    rw [hG.degree_mul, hwdef, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNk]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hwdef, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left hdeg.symm hu0 hlead
  have hnat : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hnat n (u - w * G) rfl hu'W
  refine ⟨f + w, r, add hf hwW, hr, hrd, ?_⟩
  linear_combination he

theorem modByMonic_divByMonic {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : HasWeightedDegreeLE a (a * N) G) (hu : HasWeightedDegreeLE a n u) :
    HasWeightedDegreeLE a n (u %ₘ G) ∧ HasWeightedDegreeLE a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := exists_div_mod hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end HasWeightedDegreeLE

theorem weight_laws : WeightLaws := by
  intro K _ a
  exact ⟨fun _ _ _ _ => HasWeightedDegreeLE.mul, fun _ _ _ hu hv => ⟨HasWeightedDegreeLE.add hu hv, HasWeightedDegreeLE.sub hu hv⟩,
    fun _ _ _ h hu => HasWeightedDegreeLE.mono h hu, fun _ _ hu => HasWeightedDegreeLE.weight_innerDerivative_le_sub_one hu, fun _ _ hu => HasWeightedDegreeLE.derivative_le hu,
    fun _ _ _ _ hG hN hw hu => HasWeightedDegreeLE.modByMonic_divByMonic hG hN hw hu,
    fun _ _ _ hh => HasWeightedDegreeLE.C_mul_iff hh, fun j e => HasWeightedDegreeLE.monomial_le j e⟩

end AbcNumberFields.D
