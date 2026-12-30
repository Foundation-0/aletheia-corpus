module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace AbcFoundations

def crossing (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure RingTerm (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def RingTerm.value {N : ℕ} (t : RingTerm N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ i₀₁, ∑ i₂₃, ∑ k₀₃, ∑ k₁₂, (t.table 0 (x 0) i₀₁ k₀₃ : ℝ) * (t.table 1 (x 1) i₀₁ k₁₂ : ℝ) *
    (t.table 2 (x 2) i₂₃ k₁₂ : ℝ) * (t.table 3 (x 3) i₂₃ k₀₃ : ℝ)) / 2 ^ t.h

def RingIdentity (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → RingTerm N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * crossing N x - ∑ j, (t j).value x - Z x| ≤ acc

def NoRingIdentity : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ RingIdentity N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def NoRingIdentityHalf : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ RingIdentity N J (1 / 2) (1 / 2 ^ (C * N))

theorem RingIdentity.mul_two_pow {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : RingIdentity N J θ acc) :
    RingIdentity N J (2 ^ k * θ) (2 ^ k * acc) := by
  obtain ⟨t, Z, hZ⟩ := H
  have hint : ∀ (s : RingTerm N) x, ∃ n : ℤ, s.value x = n / 2 ^ s.h := fun s x =>
    ⟨∑ i₀₁, ∑ i₂₃, ∑ k₀₃, ∑ k₁₂, (s.table 0 (x 0) i₀₁ k₀₃ : ℤ) * (s.table 1 (x 1) i₀₁ k₁₂ : ℤ) *
      (s.table 2 (x 2) i₂₃ k₁₂ : ℤ) * (s.table 3 (x 3) i₂₃ k₀₃ : ℤ), by simp [RingTerm.value]⟩
  let t' : Fin J → RingTerm N := fun j => { t j with h := (t j).h - k }
  have hdiff : ∀ j x, ∃ n : ℤ, 2 ^ k * (t j).value x = (t' j).value x + n := by
    intro j x
    obtain ⟨n, hn⟩ := hint (t j) x
    have hn' : (t' j).value x = n / 2 ^ ((t j).h - k) := by
      have : (t j).value x * 2 ^ (t j).h = n := by rw [hn]; field_simp
      rw [← this]; simp [RingTerm.value, t']
    rcases le_total k (t j).h with hk | hk
    · refine ⟨0, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hn', hn, hd, Nat.add_sub_cancel_left, pow_add]; field_simp; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨(2 ^ d - 1) * n, ?_⟩
      rw [hn', hn, Nat.sub_eq_zero_of_le hk, hd, pow_add]; push_cast; field_simp; ring
  choose n hn using hdiff
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, n j x, fun x => ?_⟩
  have : 2 ^ k * θ * crossing N x - ∑ j, (t' j).value x - ((2 ^ k * Z x + ∑ j, n j x : ℤ) : ℝ)
      = 2 ^ k * (θ * crossing N x - ∑ j, (t j).value x - Z x) := by
    rw [mul_sub, mul_sub, Finset.mul_sum]; simp only [hn, Finset.sum_add_distrib]; push_cast; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hZ x) (by positivity)

theorem RingIdentity.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc') (H : RingIdentity N J θ acc) :
    RingIdentity N J θ acc' :=
  let ⟨t, Z, hZ⟩ := H; ⟨t, Z, fun x => (hZ x).trans h⟩

theorem NoRingIdentityHalf.weaken (H : NoRingIdentityHalf) : NoRingIdentity := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C + 1, hδ, (H.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J hJ hI
  obtain ⟨k, hk⟩ : ∃ k, (C + 1) * N = k + 1 := ⟨(C + 1) * N - 1, by have : 1 ≤ (C + 1) * N := Nat.mul_pos (by omega) h1; omega⟩
  have h2 := hI.mul_two_pow k
  have e1 : (2 : ℝ) ^ k * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hk, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J hJ (h2.mono ?_)
  have e2 : 2 * (C + 1) * N = k + (C * N + (N + 1)) := by nlinarith
  rw [e2, pow_add, pow_add]
  have : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ k * 2 ^ (C * N) by positivity]

end AbcFoundations
