module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private def thetaSeriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

private def shiftedTheta (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, thetaSeriesTerm τ ((fun j => (n j : ℂ)) + α) w

private lemma thetaFunction_eq_shiftedTheta (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Characteristic g M) :
    thetaFunction M τ z c = shiftedTheta τ (fun j => ((c.1 j : ℕ) : ℂ) / M)
      (z + fun j => ((c.2 j : ℕ) : ℂ) / M) := rfl

private lemma dotProduct_mulVec_comm_of_isSymm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P : Fin g → ℂ) : P ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ P := by
  rw [dotProduct_mulVec, dotProduct_comm (P ᵥ* τ), ← mulVec_transpose, hτ.eq]

private lemma shiftedTheta_add_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α P w : Fin g → ℂ) :
    shiftedTheta τ (α + P) w =
      exp (Real.pi * I * (P ⬝ᵥ τ *ᵥ P) + 2 * Real.pi * I * (P ⬝ᵥ w)) *
        shiftedTheta τ α (w + τ *ᵥ P) := by
  unfold shiftedTheta
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← add_assoc]
  unfold thetaSeriesTerm
  rw [← exp_add]
  congr 1
  generalize (fun j => (n j : ℂ)) + α = u
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProduct_mulVec_comm_of_isSymm hτ u P]
  ring

private lemma shiftedTheta_add_int (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (k : Fin g → ℤ) :
    shiftedTheta τ (α + fun j => (k j : ℂ)) w = shiftedTheta τ α w := by
  unfold shiftedTheta
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq _)
  congr 1
  funext n
  refine congrArg (fun u => thetaSeriesTerm τ u w) ?_
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

private lemma shiftedTheta_add_int_arg (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (l : Fin g → ℤ) :
    shiftedTheta τ α (w + fun j => (l j : ℂ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ))) * shiftedTheta τ α w := by
  unfold shiftedTheta
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold thetaSeriesTerm
  have hn : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((n ⬝ᵥ l : ℤ) : ℂ) := by
    simp [dotProduct]
  have hu : ((fun j => (n j : ℂ)) + α) ⬝ᵥ (fun j => (l j : ℂ)) =
      ((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ) := by
    rw [add_dotProduct, hn]
  rw [dotProduct_add, hu, ← exp_add]
  have key : Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
        2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w +
          (((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ))) =
      (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ)) +
        (Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
          2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w))) +
        ((n ⬝ᵥ l : ℤ) : ℂ) * (2 * Real.pi * I) := by
    ring
  rw [key, exp_add _ ((n ⬝ᵥ l : ℤ) * (2 * Real.pi * I)), exp_int_mul_two_pi_mul_I, mul_one]

private lemma cast_mod_div_eq {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (a x : ℕ) :
    (((a + K * x) % (N * K) : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) =
      (a : ℂ) / ((N * K : ℕ) : ℂ) + (x : ℂ) / N +
        (((-(((a + K * x) / (N * K) : ℕ) : ℤ)) : ℤ) : ℂ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  generalize (a + K * x) / (N * K) = q at h ⊢
  have hc : (((a + K * x) % (N * K) : ℕ) : ℂ) = a + K * x - (N * K : ℂ) * (q : ℂ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [hc, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  field_simp
  ring

private lemma int_dvd_sub_mod (N K a x : ℕ) :
    (K : ℤ) ∣ (a : ℤ) - (((a + K * x) % (N * K) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  refine ⟨N * (((a + K * x) / (N * K) : ℕ) : ℤ) - x, ?_⟩
  have h' : (((a + K * x) % (N * K) : ℕ) : ℤ) +
      N * K * (((a + K * x) / (N * K) : ℕ) : ℤ) = a + K * x := by
    exact_mod_cast h
  linear_combination -h'

private def classShift (N K : ℕ) (hNK : 0 < N * K) (c : Characteristic g (N * K))
    (d : Characteristic g N) : Characteristic g (N * K) :=
  (fun j => ⟨((c.1 j : ℕ) + K * (d.1 j : ℕ)) % (N * K), Nat.mod_lt _ hNK⟩,
    fun j => ⟨((c.2 j : ℕ) + K * (d.2 j : ℕ)) % (N * K), Nat.mod_lt _ hNK⟩)

private lemma sameClass_classShift {N K : ℕ} (hN : 0 < N) (hNK : 0 < N * K)
    (c : Characteristic g (N * K)) (d : Characteristic g N) :
    SameClass (N * K) N c (classShift N K hNK c d) := by
  intro j
  rw [Nat.mul_div_cancel_left K hN]
  exact ⟨int_dvd_sub_mod N K _ _, int_dvd_sub_mod N K _ _⟩

private lemma thetaConstant_classShift_ne_zero {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (c : Characteristic g (N * K))
    (d : Characteristic g N)
    (hd : thetaFunction N τ (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) d ≠ 0) :
    thetaConstant (N * K) τ (classShift N K (Nat.mul_pos hN hK) c d) ≠ 0 := by
  set P : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hP
  set Q : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hQ
  set D : Fin g → ℂ := fun j => ((d.1 j : ℕ) : ℂ) / N with hD
  set E : Fin g → ℂ := fun j => ((d.2 j : ℕ) : ℂ) / N with hE
  set c' := classShift N K (Nat.mul_pos hN hK) c d with hc'
  obtain ⟨k, hk⟩ : ∃ k : Fin g → ℤ,
      (fun j => ((c'.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = P + D + fun j => (k j : ℂ) :=
    ⟨fun j => -(((c.1 j + K * d.1 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact cast_mod_div_eq hN hK _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin g → ℤ,
      (fun j => ((c'.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = Q + E + fun j => (l j : ℂ) :=
    ⟨fun j => -(((c.2 j + K * d.2 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact cast_mod_div_eq hN hK _ _⟩
  rw [thetaFunction_eq_shiftedTheta] at hd
  rw [thetaConstant, thetaFunction_eq_shiftedTheta, zero_add, hk, hl, shiftedTheta_add_int,
    shiftedTheta_add_int_arg, add_comm P D, shiftedTheta_add_shift hτ,
    show Q + E + τ *ᵥ P = τ *ᵥ P + Q + E by abel]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hd)

theorem nullClassNonzeroOf_holds : NullClassNonzeroOf := by
  intro hvec g N M τ c hN hM hNM hτ
  obtain ⟨K, rfl⟩ := hNM
  have hN0 : 0 < N := by omega
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (hvec g N τ
    (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) hN hτ)
  refine ⟨classShift N K (Nat.mul_pos hN0 hK0) c d, sameClass_classShift hN0 _ c d,
    thetaConstant_classShift_ne_zero hN0 hK0 hτ.1 c d ?_⟩
  simpa only [thetaFunctionVector, Pi.zero_apply] using hd

end AbcNumberFields.ThetaHeights
