module

public import AbelianVarieties.ThetaHeight.MinkowskiBound

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ThetaHeightTheory.Fresh

open Matrix

theorem quad_ge_of_diagProd {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (hdet : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have hspos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with hZ
  have hZq : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, hZ, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (hspos i).ne'
    have hj := (hspos j).ne'
    field_simp
  have hZh : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [hZ, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have hZpsd : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg hZh fun x => by rw [star_trivial, hZq]; exact hnn _
  have hZdiag : ∀ i, Z i i = 1 := fun i => by
    simp only [hZ, of_apply, hss]; exact div_self (hdiag i).ne'
  have hZeq : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [hZ, of_apply, mul_diagonal, diagonal_mul]
    have hi := (hspos i).ne'
    have hj := (hspos j).ne'
    field_simp
  have hprod1 : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (hspos i).ne'
    field_simp
  have hdetZ : Z.det * ∏ i, Y i i = Y.det := by
    rw [hZeq, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [hprod1, one_mul]
  have hZdet0 : 0 ≤ Z.det := hZpsd.det_nonneg
  have hCZ : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := hdetZ.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP hZdet0
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 hdet
  set μ := hZh.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hZpsd.eigenvalues_nonneg i
  have hdetμ : Z.det = ∏ i, μ i := by
    have := hZh.det_eq_prod_eigenvalues
    simpa using this
  have htrμ : ∑ i, μ i = g := by
    have htr : Z.trace = ∑ i, μ i := by simpa using hZh.trace_eq_sum_eigenvalues
    rw [← htr, trace]
    simp [hZdiag]
  have hμle : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have hCpos : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have hμlow : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have hrest : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => hμle j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hgpos : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos hCpos hgpos)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← hdetμ]; exact hCZ
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest (hμ0 i)) hCpos.le
    linarith
  have key := quad_ge_of_eigenvalues hZh _ hμlow (fun i => s i * m i)
  rw [hZq] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (hspos i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem minkowski_of_jacobi (h : Jacobi) : Minkowski := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨U0, hU0, hmin0⟩ := exists_min hY
  set σ := Tuple.sort (fun i => congr U0 Y i i) with hσ
  set U := U0.submatrix id σ with hUdef
  have hU : IsUnit U.det := isUnit_det_submatrix hU0 σ
  have hmin : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → diagProd U Y ≤ diagProd V Y := by
    intro V hV; rw [hUdef, diagProd_submatrix]; exact hmin0 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hUdef, congr_submatrix, congr_submatrix]
    exact Tuple.monotone_sort (fun i => congr U0 Y i i) hij
  · intro i j hij
    exact two_abs_le_of_min hY hU hmin i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, hVle⟩ := diagProd_le_of_jacobi h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [det_congr hU]
      exact (hmin V hV).trans hVle
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [congr_apply, congr_apply, quad_symm hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have hdet : 0 < (congr U Y).det := by rw [det_congr hU]; exact hY.det_pos
    exact quad_ge_of_diagProd C hsym hnn (diag_pos hY hU) hdet hP m

end ThetaHeightTheory.Fresh
