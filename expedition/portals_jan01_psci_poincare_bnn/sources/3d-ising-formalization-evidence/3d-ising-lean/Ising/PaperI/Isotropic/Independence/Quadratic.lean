import Ising.PaperI.Isotropic.ThetaFields.Tower

/-!
# The unique quadratic subfield of the theta fields `K_d`

Running text of the combined manuscript (`ising_obstructions_combined.tex`, after equation
`eq:psia`): "For `d ≥ 2`, the unique quadratic subfield of `K_d` is `F₂(x, u_{3,1})`, where
`u_{3,1}² + u_{3,1} = x`" and "every nontrivial intermediate field of this cyclic extension of
order `d` contains `K_2`".

Here `Ω = F₂⸨x⸩`, `𝔽 = F₂(x)`, `K_d = thetaTowerField combI2_q0 n` with `d = 2ⁿ`, and the
manuscript's `u_{m,r}` with `d = 2^{m-2}` is `thetaTowerU combI2_q0 (m - 2) r`, so that
`u_{3,1} = thetaTowerU combI2_q0 1 1` and `K_2 = thetaTowerField combI2_q0 1`.

* `combQI_u31_sq`: `u_{3,1}² + u_{3,1} = x`;
* `combQI_K2_eq_adjoin`: `K_2 = F₂(x)(u_{3,1})`, of degree two;
* `combQI_K2_le`: every intermediate field `F ≠ F₂(x)` of `K_d/F₂(x)` contains `K_2`;
* `combQI_quadratic_unique`, `combQI_quadratic_subfield`: for `d ≥ 2` the field `K_2` is the
  unique intermediate field of `K_d/F₂(x)` of degree two.

The proof is the Galois correspondence for the cyclic extension `K_d/F₂(x)` of degree `2ⁿ`
(`combR_Kx_galois`): in a cyclic group of order `2^{m+1}` the subgroup of order `2^m` is the set
of solutions of `g^{2^m} = 1` and contains every proper subgroup (`combQI_cyclic_two_group`).
-/

set_option autoImplicit false

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- **`u_{3,1}² + u_{3,1} = x`**: the Artin–Schreier equation of the generator of the quadratic
subfield (`combI2_diff_AS_x` at the bottom level, where `u_{2,1} = 1`). -/
theorem combQI_u31_sq :
    thetaTowerU combI2_q0 1 1 ^ 2 + thetaTowerU combI2_q0 1 1 = combI2_x := by
  have h := (combI2_diff_AS_x 0).1
  have h0 : thetaTowerU combI2_q0 0 1 = 1 := by
    have h1 := thetaTowerField_U_zero combI2_q0 combI2_q0_spec.1
    rwa [Nat.cast_one] at h1
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  rw [show ((2 : ℤ) ^ (0 + 1) - 1) = 1 by norm_num, h0, zero_add, pow_zero, pow_one, one_mul,
    one_pow, mul_one] at h
  linear_combination h - combI2_x * h2

/-- `K_1 = F₂(x)`: the bottom theta field is the base field. -/
theorem combQI_K1_eq_bot : thetaTowerField combI2_q0 0 = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp (by rw [combR_Kx_finrank, pow_zero])

/-- **`K_2 = F₂(x, u_{3,1})`**, a quadratic extension of `F₂(x)`. -/
theorem combQI_K2_eq_adjoin :
    thetaTowerField combI2_q0 1 = IntermediateField.adjoin 𝔽 {thetaTowerU combI2_q0 1 1} ∧
      Module.finrank 𝔽 (thetaTowerField combI2_q0 1) = 2 := by
  refine ⟨?_, by rw [combR_Kx_finrank, pow_one]⟩
  have h := combI2_K_succ 0
  rw [zero_add, combQI_K1_eq_bot] at h
  rw [h]
  refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ (by simp))
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | hx)
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  · exact (bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ _) hx

/-- **Cyclic `2`-groups.** In a cyclic group of order `2^{m+1}`, a subgroup `H₁` of order `2^m`
contains every proper subgroup: `H₁` is the set of solutions of `g^{2^m} = 1`. -/
theorem combQI_cyclic_two_group {G : Type*} [Group G] [IsCyclic G] (m : ℕ)
    (hG : Nat.card G = 2 ^ (m + 1)) (H₁ H : Subgroup G) (h₁ : Nat.card H₁ = 2 ^ m)
    (hH : H ≠ ⊤) : H ≤ H₁ := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have : Fintype G := Fintype.ofFinite G
  -- `H₁` is the set of solutions of `g ^ 2 ^ m = 1`
  have hsub : (H₁ : Set G) ⊆
      ((Finset.univ.filter fun a : G ↦ a ^ 2 ^ m = 1 : Finset G) : Set G) := by
    intro x hx
    have h := pow_card_eq_one' (G := H₁) (x := ⟨x, hx⟩)
    rw [h₁] at h
    have h' : x ^ 2 ^ m = 1 := by
      have := congrArg (Subtype.val : H₁ → G) h
      simpa using this
    simpa using h'
  have hcard : ((Finset.univ.filter fun a : G ↦ a ^ 2 ^ m = 1 : Finset G) : Set G).ncard ≤
      (H₁ : Set G).ncard := by
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, h₁]
    exact IsCyclic.card_pow_eq_one_le (by positivity)
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  -- the order of a proper subgroup divides `2 ^ m`
  obtain ⟨k, hk, hHk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ H.card_subgroup_dvd_card)
  have hkm : k ≤ m := by
    rcases Nat.lt_or_ge m k with hlt | hle
    · exfalso
      have hk' : k = m + 1 := by omega
      exact hH (H.eq_top_of_card_eq (by rw [hHk, hk', hG]))
    · exact hle
  intro x hx
  have h := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
  rw [hHk] at h
  have h' : x ^ 2 ^ k = 1 := by
    have := congrArg (Subtype.val : H → G) h
    simpa using this
  have h'' : x ^ 2 ^ m = 1 := by
    rw [show 2 ^ m = 2 ^ k * 2 ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm], pow_mul, h',
      one_pow]
  have hxS : x ∈ ((Finset.univ.filter fun a : G ↦ a ^ 2 ^ m = 1 : Finset G) : Set G) := by
    simpa using h''
  rw [← heq] at hxS
  exact hxS

/-- **Galois correspondence in a cyclic tower of degree `2^{m+1}`**: if `K/F₂(x)` is Galois with
cyclic group of order `2^{m+1}` and `K₁ ≤ K` has degree two, then every intermediate field
`F ≠ F₂(x)` of `K` contains `K₁`. -/
theorem combQI_cyclic_tower_le {K K₁ F : IntermediateField 𝔽 Ω} [FiniteDimensional 𝔽 K]
    [IsGalois 𝔽 K] [IsCyclic (K ≃ₐ[𝔽] K)] (m : ℕ) (hK : Module.finrank 𝔽 K = 2 ^ (m + 1))
    (hK1 : K₁ ≤ K) (h1 : Module.finrank 𝔽 K₁ = 2) (hF : F ≤ K) (hne : F ≠ ⊥) : K₁ ≤ F := by
  have hF' : IntermediateField.restrict hF ≠ ⊥ := by
    intro h
    apply hne
    rw [← IntermediateField.lift_restrict hF, h, IntermediateField.lift_bot]
  have hH : (IntermediateField.restrict hF).fixingSubgroup ≠ ⊤ := by
    intro h
    apply hF'
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hF), h,
      IsGalois.fixedField_top]
  have hcardG : Nat.card (K ≃ₐ[𝔽] K) = 2 ^ (m + 1) := by
    rw [IsGalois.card_aut_eq_finrank, hK]
  have hcard1 : Nat.card (IntermediateField.restrict hK1).fixingSubgroup = 2 ^ m := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have hmul := Module.finrank_mul_finrank 𝔽 (IntermediateField.restrict hK1) K
    rw [hK, ← (IntermediateField.restrictAlgEquiv hK1).toLinearEquiv.finrank_eq, h1,
      pow_succ, mul_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hle := combQI_cyclic_two_group m hcardG _ _ hcard1 hH
  have hfield : IntermediateField.restrict hK1 ≤ IntermediateField.restrict hF := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hF),
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact hle
  intro x hx
  exact (IntermediateField.mem_restrict hF ⟨x, hK1 hx⟩).mp
    (hfield ((IntermediateField.mem_restrict hK1 ⟨x, hK1 hx⟩).mpr hx))

/-- **Every nontrivial intermediate field of `K_d/F₂(x)` contains `K_2`** (`d = 2ⁿ`; for
`d = 1` there is no intermediate field other than `F₂(x)`). -/
theorem combQI_K2_le (n : ℕ) (F : IntermediateField 𝔽 Ω)
    (hF : F ≤ thetaTowerField combI2_q0 n) (hne : F ≠ ⊥) : thetaTowerField combI2_q0 1 ≤ F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (le_bot_iff.mp (combQI_K1_eq_bot ▸ hF)) hne
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hgal, hcyc, -⟩ := combR_Kx_galois (m + 1)
  exact combQI_cyclic_tower_le m (combR_Kx_finrank (m + 1))
    (thetaTower_mono combI2_q0 (by omega)) combQI_K2_eq_adjoin.2 hF hne

/-- **The quadratic subfield of `K_d` is unique**: an intermediate field of `K_d/F₂(x)` of
degree two is `K_2 = F₂(x, u_{3,1})`. -/
theorem combQI_quadratic_unique (n : ℕ) (F : IntermediateField 𝔽 Ω)
    (hF : F ≤ thetaTowerField combI2_q0 n) (h2 : Module.finrank 𝔽 F = 2) :
    F = thetaTowerField combI2_q0 1 := by
  have hne : F ≠ ⊥ := by
    intro h
    rw [h, IntermediateField.finrank_bot] at h2
    exact absurd h2 (by norm_num)
  have hle := combQI_K2_le n F hF hne
  have : FiniteDimensional 𝔽 F := Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  exact (IntermediateField.eq_of_le_of_finrank_eq hle (by rw [combQI_K2_eq_adjoin.2, h2])).symm

/-- **For `d ≥ 2`, the unique quadratic subfield of `K_d` is `F₂(x, u_{3,1})`**: an
intermediate field `F` of `K_d/F₂(x)`, `d = 2ⁿ ≥ 2`, has degree two if and only if
`F = F₂(x)(u_{3,1})`, where `u_{3,1}² + u_{3,1} = x` (`combQI_u31_sq`). -/
theorem combQI_quadratic_subfield (n : ℕ) (hn : 1 ≤ n) (F : IntermediateField 𝔽 Ω) :
    (F ≤ thetaTowerField combI2_q0 n ∧ Module.finrank 𝔽 F = 2) ↔
      F = IntermediateField.adjoin 𝔽 {thetaTowerU combI2_q0 1 1} := by
  rw [← combQI_K2_eq_adjoin.1]
  constructor
  · rintro ⟨hF, h2⟩
    exact combQI_quadratic_unique n F hF h2
  · rintro rfl
    exact ⟨thetaTower_mono combI2_q0 hn, combQI_K2_eq_adjoin.2⟩

end Ising3D
