module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ModularTransformation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

private lemma even_dotProduct_mulVec_sub_diag {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (hB : B.IsSymm) (n : Fin g → ℤ) :
    Even (n ⬝ᵥ B *ᵥ n - n ⬝ᵥ fun j => B j j) := by
  set L : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if j < i then B i j else 0
  have hdec : B = L + Lᵀ + diagonal (fun j => B j j) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [L, h, not_lt.mpr h.le, h.ne, hB.apply]
    · simp [L]
    · simp [L, h, not_lt.mpr h.le, h.ne']
  have hT : n ⬝ᵥ Lᵀ *ᵥ n = n ⬝ᵥ L *ᵥ n := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsplit : n ⬝ᵥ B *ᵥ n =
      2 * (n ⬝ᵥ L *ᵥ n) + n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n := by
    conv_lhs => rw [hdec]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT]
    ring
  have hD : n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n - (n ⬝ᵥ fun j => B j j) =
      ∑ i, B i i * (n i * (n i - 1)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  rw [hsplit, add_sub_assoc, hD]
  refine (even_two_mul _).add (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => ?_))
  exact Dvd.dvd.mul_left (even_iff_two_dvd.mp (Int.even_mul_pred_self (n i))) _

private lemma dotProduct_mulVec_comm_of_symm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ)
    (hA : Aᵀ = A) (v w : Fin g → ℂ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem thetaCharTranslation_holds : ThetaCharTranslation := by
  intro g τ _ B hB α β
  unfold thetaChar
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := even_dotProduct_mulVec_sub_diag B hB n
  refine ⟨m, ?_⟩
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  set Bc : Matrix (Fin g) (Fin g) ℂ := B.map (Int.cast : ℤ → ℂ)
  set nc : Fin g → ℂ := fun j => (n j : ℂ)
  set ac : Fin g → ℂ := fun j => (α j : ℂ)
  set dc : Fin g → ℂ := fun j => (B j j : ℂ)
  have hsymm : Bcᵀ = Bc := by
    ext i j
    simp [Bc, hB.apply i j]
  have huv : u = nc + ac := rfl
  have h1 : u ⬝ᵥ (τ + Bc) *ᵥ u = u ⬝ᵥ τ *ᵥ u +
      (nc ⬝ᵥ Bc *ᵥ nc + 2 * (nc ⬝ᵥ Bc *ᵥ ac) + ac ⬝ᵥ Bc *ᵥ ac) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [huv, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_mulVec_comm_of_symm Bc hsymm ac nc]
    ring
  have hvec :
      (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2) j : ℂ)) =
        (fun j => (β j : ℂ)) + Bc *ᵥ ac + (1 / 2 : ℂ) • dc := by
    ext j
    simp [Bc, ac, dc, mulVec, dotProduct]
    ring
  have h2 : u ⬝ᵥ (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α +
      fun j => (B j j : ℝ) / 2) j : ℂ)) = u ⬝ᵥ (fun j => (β j : ℂ)) +
      (nc ⬝ᵥ Bc *ᵥ ac + ac ⬝ᵥ Bc *ᵥ ac) + (nc ⬝ᵥ dc + ac ⬝ᵥ dc) / 2 := by
    rw [hvec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, huv]
    simp only [add_dotProduct]
    ring
  have h3 : (((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ)) : ℂ) = ac ⬝ᵥ Bc *ᵥ ac := by
    simp [Bc, ac, mulVec, dotProduct]
  have h4 : (((α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)) : ℂ) = ac ⬝ᵥ dc := by
    simp [ac, dc, dotProduct]
  have h5 : nc ⬝ᵥ Bc *ᵥ nc - nc ⬝ᵥ dc = 2 * (m : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast [dotProduct, mulVec] at this
    simp only [Bc, nc, dc, dotProduct, mulVec, Matrix.map_apply]
    rw [this]
    ring
  linear_combination (Real.pi * I) * h1 - (2 * Real.pi * I) * h2 + (Real.pi * I) * h3 +
    (Real.pi * I) * h4 + (Real.pi * I) * h5

end AbcNumberFields.ThetaHeights
