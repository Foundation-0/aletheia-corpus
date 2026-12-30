import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

variable {m : ℕ}

theorem weight_eq (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def WeightedOrderIdeal₂ (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    rw [map_add, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro s f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hp'
    rw [hf p.2 (by omega), mul_zero]

theorem mem_Wid {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ WeightedOrderIdeal₂ w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem Wid_mul (w : Fin m → ℕ) (a b : ℕ) : WeightedOrderIdeal₂ w a * WeightedOrderIdeal₂ w b ≤ WeightedOrderIdeal₂ w (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg μ hμ
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
  rw [map_add] at hp'
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem mS_le_weightedIdeal_one (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : mS m ≤ WeightedOrderIdeal₂ w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [weight_eq] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem pow_le_Wid (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : mS m ^ n ≤ WeightedOrderIdeal₂ w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (mS_le_weightedIdeal_one w hw)).trans (Wid_mul w n 1)

open Classical in
def part (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem coeff_X_mul_part (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * part f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have hadd : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [hadd]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem decomp (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * part f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [coeff_X_mul_part]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have hne : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set j0 := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' hne with hj0
    have hj0m : μ j0 ≠ 0 := by
      have := Finset.min'_mem _ hne
      rw [← hj0] at this
      simpa using this
    have hmin : ∀ i : Fin m, μ i ≠ 0 → j0 ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single j0]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr hj0m, fun i hi => by
        by_contra h; exact absurd (hmin i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (hmin j (by omega)) (not_le.mpr h)
      · exact hj0m (h2 j0 h)
    · intro h
      exact absurd (Finset.mem_univ j0) h

theorem mem_sq (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ mS m ^ 2 := by
  rw [decomp f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show part f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem loc_onto {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (hE1 : (1 : P) ∈ E 0) (hEmono : Monotone E)
    (hEmul : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (hℓE : ∀ i ∈ s, ℓ i ∈ E 2)
    (hℓm : ∀ i ∈ s, Φ (ℓ i) ∈ mS m)
    (hspan : ∀ r ∈ mS m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ mS m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ mS m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ mS m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ mS m ^ k ∧ g - Φ q ∈ mS m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ hE1, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨q1, hq1E, hq1m, hq1⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := hspan r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have hl'E : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hℓE i hi)
        have hΦl' : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have hΦl'm : Φ l' ∈ mS m := by
          rw [hΦl']
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (hℓm i hi)
        refine ⟨q1 * l', ?_, ?_, ?_⟩
        · have := hEmul _ _ _ _ hq1E hl'E
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul hq1m hΦl'm
        · rw [map_mul, show g1 * r - Φ q1 * Φ l' = (g1 - Φ q1) * r + Φ q1 * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul hq1 hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul hq1m (by rw [hΦl']; exact hc)
      · rintro x y ⟨qx, hqxE, hqxm, hqx⟩ ⟨qy, hqyE, hqym, hqy⟩
        refine ⟨qx + qy, Submodule.add_mem _ hqxE hqyE, by rw [map_add]; exact Ideal.add_mem _ hqxm hqym, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ qy) = (x - Φ qx) + (y - Φ qy) by ring]
        exact Ideal.add_mem _ hqx hqy
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, hqE, hq⟩ := ih f
    obtain ⟨q', hq'E, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', hEmono (by omega) (Submodule.add_mem _ hqE hq'E), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem succ_pow_le (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := succ_pow_le b k
    have hb : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc (b + 1) ^ (k + 1 + 1) = (b + 1) ^ (k + 1) * (b + 1) := pow_succ _ _
        _ ≤ (b ^ (k + 1) + (k + 1) * (b + 1) ^ k) * (b + 1) := Nat.mul_le_mul_right _ ih
        _ = b ^ (k + 1 + 1) + b ^ (k + 1) + (k + 1) * (b + 1) ^ (k + 1) := by ring
        _ ≤ b ^ (k + 1 + 1) + (k + 1 + 1) * (b + 1) ^ (k + 1) := by
          have h2 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
          nlinarith [h2]

theorem lim_bound (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
    X ≤ A ^ m := by
  have h2 : ∀ n, 1 ≤ n → X * n ^ m ≤ (A * n + 1) ^ m := by
    intro n hn
    have := h (C * n) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [show A * (C * n) + C = C * (A * n + 1) by ring, mul_pow, mul_pow,
      show X * (C ^ m * n ^ m) = C ^ m * (X * n ^ m) by ring] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))
  rcases m with _ | m
  · simpa using h2 1 le_rfl
  by_contra hX
  push Not at hX
  set n := (m + 1) * (A + 1) ^ m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have e1 := h2 n hn1
  have e2 := succ_pow_le (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have e3 : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have e4 : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have e5 : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := e4.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ e3) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have e6 : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at e5
    exact Nat.le_of_mul_le_mul_right e5 (Nat.pow_pos hn1)
  omega

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
