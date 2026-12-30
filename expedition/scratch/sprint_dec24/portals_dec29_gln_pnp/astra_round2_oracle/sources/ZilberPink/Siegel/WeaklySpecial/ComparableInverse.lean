import Mathlib
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
namespace SiegelZilberPink

open Matrix

section

variable {κ : Type} [Fintype κ]

private lemma sq_dotProduct_mulVec_le {Q : Matrix κ κ ℝ} (hs : Q.IsSymm)
    (hp : ∀ m : κ → ℝ, 0 ≤ m ⬝ᵥ Q *ᵥ m) (u v : κ → ℝ) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have hvu : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hs.eq]
  have h : ∀ t : ℝ,
      0 ≤ (v ⬝ᵥ Q *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ Q *ᵥ v) * t + u ⬝ᵥ Q *ᵥ u := by
    intro t
    have := hp (u + t • v)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvu] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

private lemma pow_mul_prod_le_det [DecidableEq κ] {c : ℝ} (hc : 0 ≤ c) {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (hs : Q.IsSymm) (hχ : ∀ i, 0 < χ i)
    (hq : ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m) :
    c ^ Fintype.card κ * ∏ i, χ i ≤ Q.det := by
  set s : κ → ℝ := fun i => (Real.sqrt (χ i))⁻¹
  have hsχ : ∀ i, χ i * s i ^ 2 = 1 := by
    intro i
    simp only [s, inv_pow, Real.sq_sqrt (hχ i).le]
    exact mul_inv_cancel₀ (hχ i).ne'
  have hQh : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hs
  have hM := isHermitian_conjTranspose_mul_mul (diagonal s) hQh
  have hform : ∀ w : κ → ℝ, w ⬝ᵥ ((diagonal s)ᴴ * Q * diagonal s) *ᵥ w =
      (diagonal s *ᵥ w) ⬝ᵥ Q *ᵥ (diagonal s *ᵥ w) := by
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
      vecMul_transpose]
  have heig : ∀ i, c ≤ hM.eigenvalues i := by
    intro i
    have hv : ∑ k, (hM.eigenvectorBasis i) k ^ 2 = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [hM.eigenvalues_eq i, RCLike.re_to_real, star_trivial, hform]
    refine le_trans (le_of_eq ?_) (hq _)
    have hsum : ∑ k, χ k * (diagonal s *ᵥ ⇑(hM.eigenvectorBasis i)) k ^ 2 = 1 := by
      rw [← hv]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulVec_diagonal, mul_pow, ← mul_assoc, hsχ, one_mul]
    rw [hsum, mul_one]
  have hdetM : ((diagonal s)ᴴ * Q * diagonal s).det * ∏ i, χ i = Q.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial, det_diagonal]
    have : (∏ i, s i) * (∏ i, s i) * ∏ i, χ i = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [← hsχ i]; ring
    linear_combination Q.det * this
  rw [← hdetM, hM.det_eq_prod_eigenvalues]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (hχ i).le)
  calc c ^ Fintype.card κ = ∏ _i : κ, c := by simp
    _ ≤ ∏ i, hM.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ => hc) fun i _ => heig i
    _ = ∏ i, ((hM.eigenvalues i : ℝ) : ℝ) := rfl

end

theorem S1_holds : S1 := by
  intro κ _ _ c hc
  set n := Fintype.card κ with hn
  set K : ℝ := (n.factorial : ℝ) * (c⁻¹ + 1) ^ n / c ^ n with hK
  have hK0 : 0 ≤ K := by positivity
  have hn0 : 0 ≤ (n : ℝ) / c := by positivity
  have hL : 0 < K + n / c + 1 := by positivity
  refine ⟨(K + n / c + 1)⁻¹, inv_pos.mpr hL, ?_⟩
  rintro Q χ ⟨hs, hχ, hent, hq⟩
  have hprod : 0 < ∏ i, χ i := Finset.prod_pos fun i _ => hχ i
  have hdet := pow_mul_prod_le_det hc.le hs hχ hq
  have hdetpos : 0 < Q.det := lt_of_lt_of_le (mul_pos (pow_pos hc n) hprod) hdet
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdetpos.ne'
  have hpsd : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v =>
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => mul_nonneg (hχ i).le (sq_nonneg _)))
      (hq v)
  have hpos : Q.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs, fun x hx => ?_⟩
    rw [star_trivial]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h
      exact hx (funext fun k => not_not.mp fun hk => h ⟨k, hk⟩)
    refine lt_of_lt_of_le (mul_pos hc ?_) (hq x)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hχ i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ _, mul_pos (hχ k) (by positivity)⟩
  set B : Matrix κ κ ℝ := diagonal (fun i => (χ i)⁻¹) * Q with hB
  have hBdet : c ^ n ≤ B.det := by
    rw [hB, det_mul, det_diagonal, Finset.prod_inv_distrib, le_inv_mul_iff₀ hprod]
    linarith [hdet, mul_comm (∏ i, χ i) (c ^ n)]
  have hBpos : 0 < B.det := lt_of_lt_of_le (pow_pos hc n) hBdet
  have hone : diagonal χ * diagonal (fun i => (χ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hχ i).ne')
  have hinv : Q⁻¹ = B⁻¹ * diagonal (fun i => (χ i)⁻¹) := by
    apply inv_eq_right_inv
    have hQB : Q = diagonal χ * B := by rw [hB, ← Matrix.mul_assoc, hone, Matrix.one_mul]
    rw [hQB, Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr
      hBpos.ne'), Matrix.one_mul, hone]
  have hadj : ∀ i j, |B.adjugate i j| ≤ (n.factorial : ℝ) * (c⁻¹ + 1) ^ n := by
    intro i j
    rw [adjugate_apply]
    have h := det_le (abv := AbsoluteValue.abs) (A := B.updateRow j (Pi.single i 1))
      (x := c⁻¹ + 1) ?_
    · simpa [nsmul_eq_mul] using h
    intro k l
    have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    simp only [AbsoluteValue.abs_apply, updateRow_apply]
    split_ifs
    · have h1 : |(Pi.single i (1 : ℝ) : κ → ℝ) l| ≤ 1 := by
        by_cases h : l = i
        · subst h; simp
        · simp [h]
      linarith
    · have h1 : |B k l| ≤ c⁻¹ := by
        rw [hB, diagonal_mul, abs_mul, abs_of_pos (inv_pos.mpr (hχ k)), inv_mul_le_iff₀ (hχ k),
          le_mul_inv_iff₀ hc]
        nlinarith [hent k l]
      linarith
  have hBinv : ∀ i j, |B⁻¹ i j| ≤ K := by
    intro i j
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hBpos, hK, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (pow_pos hc n) hBdet) (hadj i j) (abs_nonneg _)
      (inv_nonneg.mpr (pow_pos hc n).le)
  have hcK : (K + n / c + 1)⁻¹ * K ≤ 1 := by
    rw [inv_mul_le_iff₀ hL]
    linarith
  have hcn : (K + n / c + 1)⁻¹ * (n / c) ≤ 1 := by
    rw [inv_mul_le_iff₀ hL]
    linarith
  refine ⟨hpos, hs.inv, fun i => inv_pos.mpr (hχ i), fun i j => ?_, fun m => ?_⟩
  ·
    rw [← hs.inv.apply i j, hinv, mul_diagonal]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hχ i))]
    calc (K + n / c + 1)⁻¹ * (|B⁻¹ j i| * (χ i)⁻¹)
        ≤ (K + n / c + 1)⁻¹ * (K * (χ i)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBinv j i)
            (inv_pos.mpr (hχ i)).le) (inv_pos.mpr hL).le
      _ = ((K + n / c + 1)⁻¹ * K) * (χ i)⁻¹ := by ring
      _ ≤ 1 * (χ i)⁻¹ := mul_le_mul_of_nonneg_right hcK (inv_pos.mpr (hχ i)).le
      _ = (χ i)⁻¹ := one_mul _
  ·
    set y := Q⁻¹ *ᵥ m with hy
    have hmy : Q *ᵥ y = m := by rw [hy, mulVec_mulVec, mul_nonsing_inv Q hunit, one_mulVec]
    have hP : m ⬝ᵥ Q⁻¹ *ᵥ m = y ⬝ᵥ Q *ᵥ y := by rw [← hy, hmy, dotProduct_comm]
    have hP0 := hpsd y
    have hmi : ∀ i, (χ i)⁻¹ * m i ^ 2 ≤ c⁻¹ * (y ⬝ᵥ Q *ᵥ y) := by
      intro i
      have hcs := sq_dotProduct_mulVec_le hs hpsd (Pi.single i 1) y
      have h1 : Pi.single i 1 ⬝ᵥ Q *ᵥ y = m i := by rw [single_one_dotProduct, hmy]
      have h2 : Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single i 1 = Q i i := by
        rw [single_one_dotProduct, mulVec_single_one]
        rfl
      rw [h1, h2] at hcs
      have hQii : Q i i ≤ χ i / c := by
        rw [le_div_iff₀ hc]
        nlinarith [hent i i, le_abs_self (Q i i)]
      rw [inv_mul_le_iff₀ (hχ i)]
      calc m i ^ 2 ≤ Q i i * (y ⬝ᵥ Q *ᵥ y) := hcs
        _ ≤ χ i / c * (y ⬝ᵥ Q *ᵥ y) := mul_le_mul_of_nonneg_right hQii hP0
        _ = χ i * (c⁻¹ * (y ⬝ᵥ Q *ᵥ y)) := by ring
    have hsum : ∑ i, (χ i)⁻¹ * m i ^ 2 ≤ n / c * (y ⬝ᵥ Q *ᵥ y) := by
      calc ∑ i, (χ i)⁻¹ * m i ^ 2 ≤ ∑ _i : κ, c⁻¹ * (y ⬝ᵥ Q *ᵥ y) :=
            Finset.sum_le_sum fun i _ => hmi i
        _ = n / c * (y ⬝ᵥ Q *ᵥ y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
          ring
    rw [hP]
    calc (K + n / c + 1)⁻¹ * ∑ i, (χ i)⁻¹ * m i ^ 2
        ≤ (K + n / c + 1)⁻¹ * (n / c * (y ⬝ᵥ Q *ᵥ y)) := by gcongr
      _ = ((K + n / c + 1)⁻¹ * (n / c)) * (y ⬝ᵥ Q *ᵥ y) := by ring
      _ ≤ 1 * (y ⬝ᵥ Q *ᵥ y) := by gcongr
      _ = y ⬝ᵥ Q *ᵥ y := one_mul _

end SiegelZilberPink
