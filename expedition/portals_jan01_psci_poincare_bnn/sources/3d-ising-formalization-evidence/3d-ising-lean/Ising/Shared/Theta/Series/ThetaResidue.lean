import Ising.Shared.Theta.Series.Eta

/-!
# Stages A4-A5, auxiliary part: residue classes `± r` modulo `4d`

Auxiliary statements for the stages A4 and A5 of the characteristic-two field theorem (see
`ThetaTowerDefs.lean`), used in `ThetaTowerTheta`.

* Arithmetic of the classes `± r` modulo `M` in `ℤ`: they depend only on `± r` modulo `M`
  (`thetaTowerSibling_dvd_congr`); a class modulo `M` splits into two classes modulo `2M`
  (`thetaTowerSibling_dvd_two_mul`); and for `4 ∣ M` the class `± r` modulo `M` is the disjoint
  union (on odd numbers) of the classes `± r` and `± (M - r)` modulo `2M`
  (`thetaTowerSibling_split`, the "sibling" classes), with the corresponding identity of
  indicators `thetaTowerSibling_ite_add`.
* The theta series `θ_{n,r}` and the products `K_r` in terms of divisibility in `ℤ`
  (`thetaTowerSibling_theta_coeff`, `thetaTowerSibling_K_eq`) and their invariance under
  `r ↦ ± r + 4d k` (`thetaTowerSibling_theta_congr`, `thetaTowerSibling_K_congr`).
-/

open PowerSeries

namespace Ising3D

/-! ### Residue classes `± r` modulo `M` -/

/-- One half of `thetaTowerSibling_dvd_congr`. -/
theorem thetaTowerSibling_dvd_imp (M r r' : ℤ) (h : M ∣ r - r' ∨ M ∣ r + r') (x : ℤ)
    (hx : M ∣ x - r ∨ M ∣ x + r) : M ∣ x - r' ∨ M ∣ x + r' := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases hx with ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inl ⟨e + c, by linear_combination he + hc⟩
  · exact Or.inr ⟨e - c, by linear_combination he - hc⟩
  · exact Or.inr ⟨e + c, by linear_combination he + hc⟩
  · exact Or.inl ⟨e - c, by linear_combination he - hc⟩

/-- The class `± r` modulo `M` depends only on `r` up to sign modulo `M`. -/
theorem thetaTowerSibling_dvd_congr (M r r' : ℤ) (h : M ∣ r - r' ∨ M ∣ r + r') (x : ℤ) :
    (M ∣ x - r ∨ M ∣ x + r) ↔ (M ∣ x - r' ∨ M ∣ x + r') := by
  refine ⟨thetaTowerSibling_dvd_imp M r r' h x, thetaTowerSibling_dvd_imp M r' r ?_ x⟩
  rcases h with h | h
  · exact Or.inl ((dvd_sub_comm).mp h)
  · exact Or.inr (by rwa [add_comm])

/-- Splitting a class modulo `M` into two classes modulo `2M`. -/
theorem thetaTowerSibling_dvd_two_mul (M x : ℤ) : M ∣ x ↔ (2 * M ∣ x ∨ 2 * M ∣ x - M) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' c
    · exact Or.inl ⟨k, by rw [hc, hk]; ring⟩
    · exact Or.inr ⟨k, by rw [hc, hk]; ring⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨2 * c, by rw [hc]; ring⟩
    · exact ⟨2 * c + 1, by linear_combination hc⟩

/-- **Sibling classes.** Let `M = 4N`. The class `± r` modulo `M` is the union of the classes
`± r` and `± (M - r)` modulo `2M`, and no odd `x` (or no `x` at all, if `r` is odd) lies in
both. -/
theorem thetaTowerSibling_split (N x r : ℤ) (hN : N ≠ 0) (hxr : Odd x ∨ Odd r) :
    ((4 * N ∣ x - r ∨ 4 * N ∣ x + r) ↔
      ((2 * (4 * N) ∣ x - r ∨ 2 * (4 * N) ∣ x + r) ∨
        (2 * (4 * N) ∣ x - (4 * N - r) ∨ 2 * (4 * N) ∣ x + (4 * N - r)))) ∧
    ¬ ((2 * (4 * N) ∣ x - r ∨ 2 * (4 * N) ∣ x + r) ∧
        (2 * (4 * N) ∣ x - (4 * N - r) ∨ 2 * (4 * N) ∣ x + (4 * N - r))) := by
  have e1 : x - (4 * N - r) = x + r - 4 * N := by ring
  have e2 : 2 * (4 * N) ∣ x + (4 * N - r) ↔ 2 * (4 * N) ∣ x - r - 4 * N := by
    have : x + (4 * N - r) = x - r - 4 * N + 2 * (4 * N) := by ring
    rw [this, dvd_add_self_right]
  refine ⟨?_, ?_⟩
  · rw [thetaTowerSibling_dvd_two_mul (4 * N) (x - r),
      thetaTowerSibling_dvd_two_mul (4 * N) (x + r), e1, e2]
    tauto
  · rintro ⟨h1, h2⟩
    have hx : Odd x := by
      rcases hxr with hx | hr
      · exact hx
      · rcases h1 with ⟨c, hc⟩ | ⟨c, hc⟩
        · have : x = r + 2 * (4 * N * c) := by linear_combination hc
          rw [this]
          exact hr.add_even (even_two_mul _)
        · have : x = 2 * (4 * N * c) - r := by linear_combination hc
          rw [this]
          exact (even_two_mul _).sub_odd hr
    have hev : ∀ c : ℤ, 2 * x ≠ 4 * c := by
      intro c hc
      have hc' : x = 2 * c := by linarith
      rw [hc'] at hx
      exact (Int.not_odd_iff_even.mpr (even_two_mul c)) hx
    have hne : ∀ c : ℤ, 4 * N * (2 * c - 1) ≠ 0 := by
      intro c hc
      have h4 : (4 * N : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hN
      have := (mul_eq_zero.mp hc).resolve_left h4
      omega
    rcases h1 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases h2 with ⟨e, he⟩ | ⟨e, he⟩
    · exact hev (N * (2 * (c + e) + 1)) (by linear_combination hc + he)
    · exact hne (e - c) (by linear_combination hc - he)
    · exact hne (c - e) (by linear_combination he - hc)
    · exact hev (N * (2 * (c + e) - 1)) (by linear_combination hc + he)

/-- Adding the indicators of two disjoint conditions. -/
theorem thetaTowerSibling_ite_add {α : Type*} [AddZeroClass α] [One α] {P P₁ P₂ : Prop}
    {dP : Decidable P} {dP₁ : Decidable P₁} {dP₂ : Decidable P₂} (h : P ↔ P₁ ∨ P₂)
    (hx : ¬ (P₁ ∧ P₂)) :
    (@ite α P₁ dP₁ 1 0) + (@ite α P₂ dP₂ 1 0) = @ite α P dP 1 0 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · exact absurd ⟨h1, h2⟩ hx
  · have hP : P := h.mpr (Or.inl h1)
    simp only [h1, h2, hP, ↓reduceIte, add_zero]
  · have hP : P := h.mpr (Or.inr h2)
    simp only [h1, h2, hP, ↓reduceIte, zero_add]
  · have hP : ¬ P := fun hP ↦ (h.mp hP).elim h1 h2
    simp only [h1, h2, hP, ↓reduceIte, add_zero]

open Classical in
/-- The coefficients of `θ_{n,r}`, with the residue conditions as divisibility in `ℤ`. -/
theorem thetaTowerSibling_theta_coeff (n : ℕ) (r : ℤ) (e : ℕ) :
    coeff e (thetaTowerLevelTheta n r) =
      if ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
        ((2 : ℤ) ^ (n + 2) ∣ m - r ∨ (2 : ℤ) ^ (n + 2) ∣ m + r) then 1 else 0 := by
  rw [thetaTowerLevelTheta, thetaTowerLattice_theta_coeff]
  refine thetaTowerLattice_ite_congr _ _ ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The product `K_r` of level `n`, with the residue conditions as divisibility in `ℤ`. -/
theorem thetaTowerSibling_K_eq (n : ℕ) (r : ℤ) :
    thetaTowerK n r = thetaTowerProd (fun m ↦
      if (2 : ℤ) ^ (n + 2) ∣ m - r ∨ (2 : ℤ) ^ (n + 2) ∣ m + r then 1 else 0) := by
  rw [thetaTowerK]
  congr 1
  funext m
  refine thetaTowerLattice_ite_congr _ _ ?_
  rw [thetaTowerLattice_zmod_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- `θ_{n,r}` depends only on `r` up to sign modulo `4d = 2^{n+2}`. -/
theorem thetaTowerSibling_theta_congr (n : ℕ) (r r' : ℤ)
    (h : (2 : ℤ) ^ (n + 2) ∣ r - r' ∨ (2 : ℤ) ^ (n + 2) ∣ r + r') :
    thetaTowerLevelTheta n r = thetaTowerLevelTheta n r' := by
  ext e
  rw [thetaTowerSibling_theta_coeff, thetaTowerSibling_theta_coeff]
  refine thetaTowerLattice_ite_congr _ _ ?_
  simp only [thetaTowerSibling_dvd_congr _ r r' h]

/-- `K_r` depends only on `r` up to sign modulo `4d = 2^{n+2}`. -/
theorem thetaTowerSibling_K_congr (n : ℕ) (r r' : ℤ)
    (h : (2 : ℤ) ^ (n + 2) ∣ r - r' ∨ (2 : ℤ) ^ (n + 2) ∣ r + r') :
    thetaTowerK n r = thetaTowerK n r' := by
  rw [thetaTowerSibling_K_eq, thetaTowerSibling_K_eq]
  congr 1
  funext m
  exact thetaTowerLattice_ite_congr _ _ (thetaTowerSibling_dvd_congr _ r r' h m)

end Ising3D
