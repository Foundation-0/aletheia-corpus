import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# The exponents of the two products

For `n`, `M`, `L` put `D i = M^(n-i) (M+1)^i`, `b i = L D i` and `a i = L D i + C i` with the
signed binomial weights `C i = (-1)^(n-i) choose n i`.
-/

namespace KoiranRealTau

open Finset

/-- The signed binomial weights. -/
def cw (n i : ℕ) : ℤ := (-1) ^ (n - i) * (n.choose i : ℤ)

/-- The base exponents. -/
def Dd (n M i : ℕ) : ℕ := M ^ (n - i) * (M + 1) ^ i

/-- Exponents of the second product. -/
def bE (n M L i : ℕ) : ℕ := L * Dd n M i

/-- Exponents of the first product. -/
def aE (n M L i : ℕ) : ℕ := ((L * Dd n M i : ℤ) + cw n i).toNat

lemma abs_cw_le (n i : ℕ) : |cw n i| ≤ 2 ^ n := by
  rw [cw, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact_mod_cast Nat.choose_le_two_pow n i

lemma cw_ne_zero {n i : ℕ} (hi : i ≤ n) : cw n i ≠ 0 := by
  rw [cw]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast (Nat.choose_pos hi).ne')

lemma Dd_pos {n M : ℕ} (hM : 1 ≤ M) (i : ℕ) : 0 < Dd n M i := by
  unfold Dd; positivity

lemma Dd_lt_succ {n M i : ℕ} (hM : 1 ≤ M) (hi : i < n) : Dd n M i < Dd n M (i + 1) := by
  unfold Dd
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  have hk' : n - (i + 1) = k := by omega
  rw [hk, hk', pow_succ, pow_succ (M + 1) i]
  have h1 : 0 < M ^ k := by positivity
  have h2 : 0 < (M + 1) ^ i := by positivity
  nlinarith [mul_pos h1 h2]

lemma Dd_strictMonoOn (n M : ℕ) (hM : 1 ≤ M) : StrictMonoOn (Dd n M) (Set.Iic n) := by
  intro i hi j hj hij
  have : ∀ d i : ℕ, i + d + 1 ≤ n → Dd n M i < Dd n M (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i h; exact Dd_lt_succ hM (by omega)
    | succ d ih =>
      intro i h
      exact (ih i (by omega)).trans (Dd_lt_succ hM (by omega))
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  exact this d i (by simpa using hj)

lemma sum_cw (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range (n + 1), cw n i = 0 := by
  have h := Int.alternating_sum_range_choose (n := n)
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ite_false] at h
  have : ∀ i ∈ range (n + 1), cw n i = (-1) ^ n * ((-1) ^ i * (n.choose i : ℤ)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [cw]
    have h1 : (-1 : ℤ) ^ n = (-1) ^ (n - i) * (-1) ^ i := by
      rw [← pow_add]; congr 1; omega
    have h2 : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    have h3 : (-1 : ℤ) ^ (n - i) = (-1) ^ n * (-1) ^ i := by
      rw [h1, mul_assoc, h2, mul_one]
    rw [h3]; ring
  rw [sum_congr rfl this, ← mul_sum, h, mul_zero]

/-- Subset sums of the base exponents are distinct. -/
lemma Dd_sum_injective (n M : ℕ) (hM : 2 ≤ M) :
    ∀ ε : ℕ → ℤ, (∀ i, |ε i| ≤ 1) →
      ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ) = 0 → ∀ i ≤ n, ε i = 0 := by
  induction n with
  | zero =>
    intro ε hε h i hi
    have : i = 0 := by omega
    subst this
    simpa [Dd] using h
  | succ n ih =>
    intro ε hε h i hi
    have hsplit : ∑ i ∈ range (n + 1 + 1), ε i * (Dd (n + 1) M i : ℤ) =
        (M : ℤ) * ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ)
          + ε (n + 1) * ((M + 1 : ℤ) ^ (n + 1)) := by
      rw [sum_range_succ, mul_sum]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
        simp only [Dd]
        have : n + 1 - j = (n - j) + 1 := by omega
        rw [this, pow_succ]
        push_cast
        ring
      · simp [Dd]
    rw [hsplit] at h
    have hdvd : (M : ℤ) ∣ ε (n + 1) * ((M + 1 : ℤ) ^ (n + 1)) := by
      refine ⟨-(∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ)), ?_⟩
      linarith
    have hmod : ((M + 1 : ℤ) ^ (n + 1)) ≡ 1 [ZMOD M] := by
      have : (M + 1 : ℤ) ≡ 1 [ZMOD M] := by
        have := (Int.emod_emod_of_dvd (1 : ℤ) (dvd_refl (M : ℤ)))
        exact Int.ModEq.add_left_cancel' 0 (by simp [Int.ModEq])
      simpa using this.pow (n + 1)
    have hdvd2 : (M : ℤ) ∣ ε (n + 1) := by
      have h3 : ε (n + 1) * ((M + 1 : ℤ) ^ (n + 1)) ≡ ε (n + 1) * 1 [ZMOD M] := hmod.mul_left _
      have := (Int.modEq_zero_iff_dvd.2 hdvd).symm.trans h3
      simpa using Int.modEq_zero_iff_dvd.1 this.symm
    have hz : ε (n + 1) = 0 := by
      have := hε (n + 1)
      rcases hdvd2 with ⟨c, hc⟩
      rw [hc, abs_mul, Nat.abs_cast] at this
      have hc0 : c = 0 := by
        by_contra hne
        have : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
        have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
        nlinarith [abs_nonneg c]
      rw [hc, hc0, mul_zero]
    rw [hz, zero_mul, add_zero] at h
    have hM0 : (M : ℤ) ≠ 0 := by positivity
    have h' := (mul_eq_zero.1 h).resolve_left hM0
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact ih ε hε h' i (by omega)
    · have : i = n + 1 := by omega
      rw [this, hz]

section props

variable {n M L : ℕ}

lemma sum_abs_cw (n : ℕ) : ∑ i ∈ range (n + 1), |cw n i| = 2 ^ n := by
  have : ∀ i ∈ range (n + 1), |cw n i| = (n.choose i : ℤ) := by
    intro i _
    rw [cw, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [sum_congr rfl this]
  exact_mod_cast Nat.sum_range_choose n

lemma Aint_pos (hM : 1 ≤ M) (i : ℕ) :
    (L : ℤ) ≤ (L * Dd n M i : ℤ) + cw n i + 2 ^ n := by
  have h1 : (1 : ℤ) ≤ Dd n M i := by exact_mod_cast Dd_pos hM i
  have h2 := abs_cw_le n i
  have h3 := neg_abs_le (cw n i)
  nlinarith

lemma aE_cast (hL : 2 ^ (n + 1) < L) (hM : 1 ≤ M) (i : ℕ) :
    (aE n M L i : ℤ) = (L * Dd n M i : ℤ) + cw n i := by
  have := Aint_pos (n := n) (L := L) hM i
  have h4 : (2 : ℤ) ^ (n + 1) < L := by exact_mod_cast hL
  rw [aE, Int.toNat_of_nonneg]
  rw [pow_succ] at h4
  linarith

lemma sum_aE_eq (hn : 1 ≤ n) (hL : 2 ^ (n + 1) < L) (hM : 1 ≤ M) :
    ∑ i ∈ range (n + 1), aE n M L i = ∑ i ∈ range (n + 1), bE n M L i := by
  have : ((∑ i ∈ range (n + 1), aE n M L i : ℕ) : ℤ) =
      ((∑ i ∈ range (n + 1), bE n M L i : ℕ) : ℤ) := by
    push_cast
    simp_rw [aE_cast hL hM, bE]
    rw [sum_add_distrib, sum_cw n hn, add_zero]
    push_cast; rfl
  exact_mod_cast this

lemma bE_injOn (hM : 2 ≤ M) (hL : 0 < L) :
    Set.InjOn (bE n M L) (Set.Iic n) := by
  intro i hi j hj h
  have : Dd n M i = Dd n M j := Nat.eq_of_mul_eq_mul_left hL h
  exact (Dd_strictMonoOn n M (by omega)).injOn hi hj this

lemma aE_injOn (hM : 2 ≤ M) (hL : 2 ^ (n + 1) < L) :
    Set.InjOn (aE n M L) (Set.Iic n) := by
  have key : ∀ i j, i < j → j ≤ n → aE n M L i ≠ aE n M L j := by
    intro i j hij hj h
    have h1 : (aE n M L i : ℤ) = aE n M L j := by rw [h]
    rw [aE_cast hL (by omega), aE_cast hL (by omega)] at h1
    have h2 : Dd n M i + 1 ≤ Dd n M j :=
      Dd_strictMonoOn n M (by omega) (by simpa using (by omega : i ≤ n)) (by simpa using hj) hij
    have h3 := abs_cw_le n i
    have h4 := abs_cw_le n j
    have h5 : (2 : ℤ) ^ (n + 1) < L := by exact_mod_cast hL
    have h6 : (Dd n M i : ℤ) + 1 ≤ Dd n M j := by exact_mod_cast h2
    rw [pow_succ] at h5
    have h7 := neg_abs_le (cw n i)
    have h8 := le_abs_self (cw n j)
    have h9 := le_abs_self (cw n i)
    have h10 := neg_abs_le (cw n j)
    have h11 : (L : ℤ) ≤ L * ((Dd n M j : ℤ) - Dd n M i) := by nlinarith [Nat.cast_nonneg (α := ℤ) L]
    nlinarith
  intro i hi j hj h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1 hj)
  · exact h1
  · exact absurd h.symm (key j i h1 hi)

lemma aE_ne_bE (hM : 2 ≤ M) (hL : 2 ^ (n + 1) < L) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    aE n M L i ≠ bE n M L j := by
  intro h
  have h1 : (aE n M L i : ℤ) = bE n M L j := by rw [h]
  rw [aE_cast hL (by omega), bE] at h1
  push_cast at h1
  have h5 : (2 : ℤ) ^ (n + 1) < L := by exact_mod_cast hL
  rw [pow_succ] at h5
  have h3 := abs_cw_le n i
  have hc : cw n i = L * (Dd n M j - Dd n M i : ℤ) := by linarith
  rcases lt_trichotomy i j with h2 | h2 | h2
  · have h6 : Dd n M i + 1 ≤ Dd n M j :=
      Dd_strictMonoOn n M (by omega) (by simpa using hi) (by simpa using hj) h2
    have h6' : (Dd n M i : ℤ) + 1 ≤ Dd n M j := by exact_mod_cast h6
    have : (L : ℤ) ≤ L * (Dd n M j - Dd n M i : ℤ) := by nlinarith
    have := le_abs_self (cw n i)
    nlinarith
  · subst h2
    exact cw_ne_zero hi (by rw [hc]; ring)
  · have h6 : Dd n M j + 1 ≤ Dd n M i :=
      Dd_strictMonoOn n M (by omega) (by simpa using hj) (by simpa using hi) h2
    have h6' : (Dd n M j : ℤ) + 1 ≤ Dd n M i := by exact_mod_cast h6
    have : (L : ℤ) ≤ L * (Dd n M i - Dd n M j : ℤ) := by nlinarith
    have := neg_abs_le (cw n i)
    nlinarith

lemma bE_sum_inj (hM : 2 ≤ M) (hL : 0 < L) {S S' : Finset ℕ}
    (hS : S ⊆ range (n + 1)) (hS' : S' ⊆ range (n + 1))
    (h : ∑ i ∈ S, bE n M L i = ∑ i ∈ S', bE n M L i) : S = S' := by
  classical
  set ε : ℕ → ℤ := fun i => (if i ∈ S then 1 else 0) - (if i ∈ S' then 1 else 0) with hε
  have hb : ∀ i, |ε i| ≤ 1 := by
    intro i; rw [hε]; dsimp only; split_ifs <;> simp
  have hsum : ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ) = 0 := by
    have e : ∀ T : Finset ℕ, T ⊆ range (n + 1) →
        ∑ i ∈ range (n + 1), (if i ∈ T then (1 : ℤ) else 0) * (Dd n M i : ℤ) =
          ∑ i ∈ T, (Dd n M i : ℤ) := by
      intro T hT
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    have e2 : ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ) =
        ∑ i ∈ range (n + 1), (if i ∈ S then (1 : ℤ) else 0) * (Dd n M i : ℤ)
         - ∑ i ∈ range (n + 1), (if i ∈ S' then (1 : ℤ) else 0) * (Dd n M i : ℤ) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; rw [hε]; ring
    rw [e2, e S hS, e S' hS']
    have : (L : ℤ) * (∑ i ∈ S, (Dd n M i : ℤ)) = L * ∑ i ∈ S', (Dd n M i : ℤ) := by
      rw [mul_sum, mul_sum]
      have := congrArg (fun x : ℕ => (x : ℤ)) h
      simpa [bE] using this
    have := mul_left_cancel₀ (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0) this
    linarith
  have hz := Dd_sum_injective n M hM ε hb hsum
  ext i
  by_cases hi : i ∈ range (n + 1)
  · have := hz i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simp only [hε] at this
    split_ifs at this <;> simp_all
  · simp only [mem_range] at hi
    exact ⟨fun h => absurd (hS h) (by simpa using hi), fun h => absurd (hS' h) (by simpa using hi)⟩

lemma aE_sum_inj (hM : 2 ≤ M) (hL : 2 ^ (n + 1) < L) {S S' : Finset ℕ}
    (hS : S ⊆ range (n + 1)) (hS' : S' ⊆ range (n + 1))
    (h : ∑ i ∈ S, aE n M L i = ∑ i ∈ S', aE n M L i) : S = S' := by
  classical
  set ε : ℕ → ℤ := fun i => (if i ∈ S then 1 else 0) - (if i ∈ S' then 1 else 0) with hε
  have hb : ∀ i, |ε i| ≤ 1 := by
    intro i; rw [hε]; dsimp only; split_ifs <;> simp
  have hL' : (2 : ℤ) ^ (n + 1) < L := by exact_mod_cast hL
  have e : ∀ T : Finset ℕ, T ⊆ range (n + 1) → ∀ f : ℕ → ℤ,
      ∑ i ∈ range (n + 1), (if i ∈ T then (1 : ℤ) else 0) * f i = ∑ i ∈ T, f i := by
    intro T hT f
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  have e2 : ∀ f : ℕ → ℤ, ∑ i ∈ range (n + 1), ε i * f i =
      ∑ i ∈ S, f i - ∑ i ∈ S', f i := by
    intro f
    rw [← e S hS f, ← e S' hS' f, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_; rw [hε]; ring
  have hA : ∑ i ∈ S, ((L * Dd n M i : ℤ) + cw n i) = ∑ i ∈ S', ((L * Dd n M i : ℤ) + cw n i) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [Nat.cast_sum] at this
    rw [sum_congr rfl fun i hi => aE_cast hL (by omega) i,
      sum_congr rfl fun i hi => aE_cast hL (by omega) i] at this
    exact this
  have hmain : (L : ℤ) * ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ)
      = - ∑ i ∈ range (n + 1), ε i * cw n i := by
    rw [mul_sum]
    have h1 := e2 (fun i => (L * Dd n M i : ℤ) + cw n i)
    rw [hA, sub_self] at h1
    simp only [mul_add, sum_add_distrib] at h1
    have : ∑ i ∈ range (n + 1), (L : ℤ) * (ε i * (Dd n M i : ℤ)) =
        ∑ i ∈ range (n + 1), ε i * (L * Dd n M i : ℤ) := by
      refine sum_congr rfl fun i _ => by ring
    rw [this]
    linarith
  have hbound : |∑ i ∈ range (n + 1), ε i * cw n i| ≤ 2 ^ n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_abs_cw n]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (cw n i), hb i, abs_nonneg (ε i)]
  have hzero : ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ) = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ)| := Int.one_le_abs hne
    have h2 : (L : ℤ) ≤ |(L : ℤ) * ∑ i ∈ range (n + 1), ε i * (Dd n M i : ℤ)| := by
      rw [abs_mul, Nat.abs_cast]; nlinarith [Nat.cast_nonneg (α := ℤ) L]
    rw [hmain, abs_neg] at h2
    rw [pow_succ] at hL'
    linarith
  have hz := Dd_sum_injective n M hM ε hb hzero
  ext i
  by_cases hi : i ∈ range (n + 1)
  · have := hz i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simp only [hε] at this
    split_ifs at this <;> simp_all
  · simp only [mem_range] at hi
    exact ⟨fun h => absurd (hS h) (by simpa using hi), fun h => absurd (hS' h) (by simpa using hi)⟩

lemma bE_bounds (hM : 1 ≤ M) {i : ℕ} (hi : i ≤ n) :
    (L : ℝ) * M ^ n ≤ bE n M L i ∧ (bE n M L i : ℝ) ≤ L * (M + 1) ^ n := by
  have h0 : Dd n M 0 ≤ Dd n M i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact le_rfl
    · exact (Dd_strictMonoOn n M hM (by simp) (by simpa using hi) hi0).le
  have h1 : Dd n M i ≤ Dd n M n := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · exact (Dd_strictMonoOn n M hM (by simpa using hi) (by simp) hlt).le
  have e0 : Dd n M 0 = M ^ n := by simp [Dd]
  have e1 : Dd n M n = (M + 1) ^ n := by simp [Dd]
  rw [e0] at h0; rw [e1] at h1
  constructor
  · have : (M ^ n : ℕ) ≤ Dd n M i := h0
    have : (L : ℝ) * ((M ^ n : ℕ) : ℝ) ≤ L * (Dd n M i : ℝ) := by
      gcongr
    simpa [bE] using this
  · have : (Dd n M i : ℝ) ≤ (((M + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    have : (L : ℝ) * (Dd n M i : ℝ) ≤ L * (((M + 1) ^ n : ℕ) : ℝ) := by gcongr
    simpa [bE] using this

lemma aE_bounds (hM : 1 ≤ M) (hL : 2 ^ (n + 1) < L) {i : ℕ} (hi : i ≤ n) :
    (L : ℝ) * M ^ n - 2 ^ n ≤ aE n M L i ∧ (aE n M L i : ℝ) ≤ L * (M + 1) ^ n + 2 ^ n := by
  have hb := bE_bounds (L := L) hM hi
  have hc : (aE n M L i : ℤ) = (bE n M L i : ℤ) + cw n i := by
    rw [aE_cast hL hM]; simp [bE]
  have hc' : (aE n M L i : ℝ) = (bE n M L i : ℝ) + (cw n i : ℝ) := by
    exact_mod_cast hc
  have h3 : |(cw n i : ℝ)| ≤ 2 ^ n := by
    have := abs_cw_le n i
    exact_mod_cast this
  rw [hc']
  constructor <;> nlinarith [abs_le.1 h3, hb.1, hb.2]

end props

end KoiranRealTau
