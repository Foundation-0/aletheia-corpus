import Ising.Shared.Lattice.Graphs.TwoPointMonotone
import Ising.Shared.Foundations.EnergyShells

/-!
# The bubble mass of a surface layer is a small fraction of the bulk
-/

namespace Ising3D

/-- The cumulative bubble mass is nondecreasing. -/
theorem bubble_mono (β : ℝ) {m n : ℕ} (h : m ≤ n) : bubble β m ≤ bubble β n := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (cube_subset_cube h) fun _ _ _ ↦ sq_nonneg _

/-- The bubble mass is nonnegative. -/
theorem bubble_nonneg (β : ℝ) (n : ℕ) : 0 ≤ bubble β n := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pushing a site with nonnegative `i`-th coordinate further out along the `i`-th axis does not
increase the two-point function. -/
theorem twoPoint_add_nsmul_unitVec_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (y : Site)
    (hy : 0 ≤ y i) (k : ℕ) : twoPoint β (y + k • unitVec i) ≤ twoPoint β y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc]
    refine (twoPoint_add_unitVec_le β hβ i _ ?_).trans ih
    simp [unitVec]
    omega

/-- Pushing a site with nonpositive `i`-th coordinate further out along the `i`-th axis does not
increase the two-point function. -/
theorem twoPoint_sub_nsmul_unitVec_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (y : Site)
    (hy : y i ≤ 0) (k : ℕ) : twoPoint β (y - k • unitVec i) ≤ twoPoint β y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← sub_sub]
    refine (twoPoint_sub_unitVec_le β hβ i _ ?_).trans ih
    simp [unitVec]
    omega

/-- The face `x i = R` of the cube of radius `R`, pushed inwards by `0, 1, …, R` steps, gives
`R + 1` disjoint slices of the cube on which the squared two-point function is at least as
large. -/
theorem succ_mul_sum_face_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (R : ℕ) :
    ((R : ℝ) + 1) * ∑ x ∈ (cube R).filter (fun x ↦ x i = (R : ℤ)), twoPoint β x ^ 2 ≤
      bubble β R := by
  have h1 (S : ℝ) : ((R : ℝ) + 1) * S = ∑ _k ∈ Finset.range (R + 1), S := by
    simp
  rw [h1, ← Finset.sum_product' (f := fun _ x ↦ twoPoint β x ^ 2), bubble]
  refine Finset.sum_le_sum_of_injOn (fun p ↦ p.2 - p.1 • unitVec i) ?_ ?_ ?_ ?_
  · rintro ⟨k, x⟩ hkx ⟨k', x'⟩ hkx' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_filter] at hkx hkx'
    have hi := congrFun h i
    simp [unitVec] at hi
    have hk : k = k' := by omega
    subst hk
    simpa using h
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, Prod.exists] at hz
    obtain ⟨k, x, ⟨hk, hx, hxi⟩, rfl⟩ := hz
    rw [mem_cube_iff_abs_le] at hx ⊢
    intro d
    by_cases hd : d = i
    · subst hd
      simp [unitVec, hxi, abs_le]
      omega
    · simpa [unitVec, hd] using hx d
  · rintro ⟨k, x⟩ hkx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hkx
    have h2 := twoPoint_add_nsmul_unitVec_le β hβ i (x - k • unitVec i) (by
      simp [unitVec, hkx.2.2]
      omega) k
    rw [sub_add_cancel] at h2
    exact pow_le_pow_left₀ (twoPoint_nonneg β hβ x) h2 2
  · intros
    positivity

/-- The face `x i = -R` of the cube of radius `R`, pushed inwards by `0, 1, …, R` steps, gives
`R + 1` disjoint slices of the cube on which the squared two-point function is at least as
large. -/
theorem succ_mul_sum_face_neg_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (R : ℕ) :
    ((R : ℝ) + 1) * ∑ x ∈ (cube R).filter (fun x ↦ x i = -(R : ℤ)), twoPoint β x ^ 2 ≤
      bubble β R := by
  have h1 (S : ℝ) : ((R : ℝ) + 1) * S = ∑ _k ∈ Finset.range (R + 1), S := by
    simp
  rw [h1, ← Finset.sum_product' (f := fun _ x ↦ twoPoint β x ^ 2), bubble]
  refine Finset.sum_le_sum_of_injOn (fun p ↦ p.2 + p.1 • unitVec i) ?_ ?_ ?_ ?_
  · rintro ⟨k, x⟩ hkx ⟨k', x'⟩ hkx' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_filter] at hkx hkx'
    have hi := congrFun h i
    simp [unitVec] at hi
    have hk : k = k' := by omega
    subst hk
    simpa using h
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, Prod.exists] at hz
    obtain ⟨k, x, ⟨hk, hx, hxi⟩, rfl⟩ := hz
    rw [mem_cube_iff_abs_le] at hx ⊢
    intro d
    by_cases hd : d = i
    · subst hd
      simp [unitVec, hxi, abs_le]
      omega
    · simpa [unitVec, hd] using hx d
  · rintro ⟨k, x⟩ hkx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hkx
    have h2 := twoPoint_sub_nsmul_unitVec_le β hβ i (x + k • unitVec i) (by
      simp [unitVec, hkx.2.2]
      omega) k
    rw [add_sub_cancel_right] at h2
    exact pow_le_pow_left₀ (twoPoint_nonneg β hβ x) h2 2
  · intros
    positivity

/-- The surface layer of the cube of radius `R` carries at most `6 / (R + 1)` of the bubble
mass: each of the six faces can be pushed inwards to `R + 1` disjoint parallel slices, on which
the two-point function is at least as large. -/
theorem succ_mul_bubble_sub_le (β : ℝ) (hβ : 0 ≤ β) (R : ℕ) (hR : 1 ≤ R) :
    ((R : ℝ) + 1) * (bubble β R - bubble β (R - 1)) ≤ 6 * bubble β R := by
  have hdiff : bubble β R - bubble β (R - 1) =
      ∑ x ∈ cube R \ cube (R - 1), twoPoint β x ^ 2 := by
    rw [bubble, bubble, ← Finset.sum_sdiff (cube_subset_cube (Nat.sub_le R 1))]
    ring
  set P : Fin 3 → ℝ := fun i ↦
    ∑ x ∈ (cube R).filter (fun x ↦ x i = (R : ℤ)), twoPoint β x ^ 2 with hP
  set N : Fin 3 → ℝ := fun i ↦
    ∑ x ∈ (cube R).filter (fun x ↦ x i = -(R : ℤ)), twoPoint β x ^ 2 with hN
  have hlayer : ∑ x ∈ cube R \ cube (R - 1), twoPoint β x ^ 2 ≤ ∑ i, (P i + N i) := by
    calc ∑ x ∈ cube R \ cube (R - 1), twoPoint β x ^ 2
        ≤ ∑ x ∈ cube R \ cube (R - 1), ∑ i, ((if x i = (R : ℤ) then twoPoint β x ^ 2 else 0) +
            (if x i = -(R : ℤ) then twoPoint β x ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.mem_sdiff, mem_cube_iff_abs_le, mem_cube_iff_abs_le] at hx
          push Not at hx
          obtain ⟨d, hd⟩ := hx.2
          have hd' := hx.1 d
          rw [Nat.cast_sub hR, lt_abs] at hd
          rw [abs_le] at hd'
          refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ add_nonneg
            (by split_ifs <;> positivity) (by split_ifs <;> positivity)) (Finset.mem_univ d))
          by_cases h : x d = (R : ℤ)
          · rw [ite_eq_left h]
            exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
      _ ≤ ∑ x ∈ cube R, ∑ i, ((if x i = (R : ℤ) then twoPoint β x ^ 2 else 0) +
            (if x i = -(R : ℤ) then twoPoint β x ^ 2 else 0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (by split_ifs <;> positivity)
              (by split_ifs <;> positivity)
      _ = ∑ i, (P i + N i) := by
          rw [Finset.sum_comm]
          simp only [hP, hN, Finset.sum_add_distrib, Finset.sum_filter]
  rw [hdiff]
  calc ((R : ℝ) + 1) * ∑ x ∈ cube R \ cube (R - 1), twoPoint β x ^ 2
      ≤ ((R : ℝ) + 1) * ∑ i, (P i + N i) := by gcongr
    _ = ∑ i, (((R : ℝ) + 1) * P i + ((R : ℝ) + 1) * N i) := by
        rw [Finset.mul_sum]
        simp only [mul_add]
    _ ≤ ∑ _i : Fin 3, (bubble β R + bubble β R) :=
        Finset.sum_le_sum fun i _ ↦
          add_le_add (succ_mul_sum_face_le β hβ i R) (succ_mul_sum_face_neg_le β hβ i R)
    _ = 6 * bubble β R := by
        simp only [Fin.sum_univ_three]
        ring

/-- One step of the radius increases the bubble mass by a factor at most `4 / 3`, once
`R ≥ 23`. -/
theorem bubble_le_four_thirds_mul (β : ℝ) (hβ : 0 ≤ β) (R : ℕ) (hR : 23 ≤ R) :
    bubble β R ≤ 4 / 3 * bubble β (R - 1) := by
  have h := succ_mul_bubble_sub_le β hβ R (by omega)
  have h0 := bubble_nonneg β R
  have h1 := bubble_nonneg β (R - 1)
  have hR' : (23 : ℝ) ≤ R := by exact_mod_cast hR
  nlinarith

end Ising3D
