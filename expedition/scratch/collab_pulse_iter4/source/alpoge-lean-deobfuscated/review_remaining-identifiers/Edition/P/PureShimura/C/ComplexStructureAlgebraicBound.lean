/- Reading edition
Shows eigenvalues and traces of bounded integer matrices skew for a positive form are
purely imaginary bounded algebraic integers, then bounds denominators and conjugates of a
complex structure in their span.
-/

import Mathlib
import P.PureShimura.T.ThetaPeriodMapFrameworkStatements

set_option autoImplicit false

namespace PureShimura2.SubdataAndModularForms

open Matrix

theorem eigenvalue_integral_bounded_imag {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) (r : Matrix (Fin m) (Fin m) ℤ)
    (B : ℕ) (hB : ∀ i j, |r i j| ≤ B)
    (hsk : (r.map (Int.cast : ℤ → ℝ))ᵀ * Q = -(Q * r.map (Int.cast : ℤ → ℝ)))
    (μ : ℂ) (v : Fin m → ℂ) (hWitness : v ≠ 0) (h : r.map (Int.cast : ℤ → ℂ) *ᵥ v = μ • v) :
    IsIntegral ℤ μ ∧ ‖μ‖ ≤ m * B ∧ μ.re = 0 := by
  classical
  obtain ⟨nonzeroIndex, hj0⟩ := Function.ne_iff.mp hWitness
  have : Nonempty (Fin m) := ⟨nonzeroIndex⟩
  refine ⟨?_, ?_, ?_⟩
  · have hDetZero2 : (Matrix.scalar (Fin m) μ - r.map (Int.cast : ℤ → ℂ)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hWitness, ?_⟩
      rw [Matrix.sub_mulVec, h]
      ext i; simp [Matrix.scalar_apply]
    refine ⟨r.charpoly, r.charpoly_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    simpa using hDetZero2
  · obtain ⟨i0, hMax⟩ := Finite.exists_max (fun i => ‖v i‖)
    have hNormPos5 : 0 < ‖v i0‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj0) (hMax nonzeroIndex)
    have hEigen14 : μ * v i0 = ∑ j, (r i0 j : ℂ) * v j := by
      have := congrFun h i0
      simp [Matrix.mulVec, dotProduct] at this
      exact this.symm
    have key : ‖μ‖ * ‖v i0‖ ≤ ((m : ℝ) * B) * ‖v i0‖ := by
      rw [← norm_mul, hEigen14]
      calc ‖∑ j, (r i0 j : ℂ) * v j‖ ≤ ∑ j, ‖(r i0 j : ℂ) * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, (B : ℝ) * ‖v i0‖ := by
            gcongr with j
            rw [norm_mul]
            gcongr
            · rw [Complex.norm_intCast]; exact_mod_cast hB i0 j
            · exact hMax j
        _ = ((m : ℝ) * B) * ‖v i0‖ := by simp [Finset.sum_const]; ring
    exact le_of_mul_le_mul_right key hNormPos5
  · set R := r.map (Int.cast : ℤ → ℝ) with hR
    set x : Fin m → ℝ := fun i => (v i).re with hxd
    set y : Fin m → ℝ := fun i => (v i).im with hyStep
    have hx : R *ᵥ x = μ.re • x - μ.im • y := by
      ext i
      have := congrArg Complex.re (congrFun h i)
      simp [Matrix.mulVec, dotProduct, R, x, y, Complex.re_sum] at this ⊢
      linarith
    have hy : R *ᵥ y = μ.re • y + μ.im • x := by
      ext i
      have := congrArg Complex.im (congrFun h i)
      simp [Matrix.mulVec, dotProduct, R, x, y, Complex.im_sum] at this ⊢
      linarith
    have hQSymm : Qᵀ = Q := by
      have := hQ.1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hK : (Q * R)ᵀ = -(Q * R) := by rw [Matrix.transpose_mul, hQSymm, hsk]
    have hz : ∀ z : Fin m → ℝ, z ⬝ᵥ ((Q * R) *ᵥ z) = 0 := by
      intro z
      have h1 : z ⬝ᵥ ((Q * R) *ᵥ z) = ((Q * R)ᵀ *ᵥ z) ⬝ᵥ z := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [hK, Matrix.neg_mulVec, neg_dotProduct] at h1
      have h2 := dotProduct_comm z ((Q * R) *ᵥ z)
      linarith
    have e1 : x ⬝ᵥ ((Q * R) *ᵥ x) = μ.re * (x ⬝ᵥ (Q *ᵥ x)) - μ.im * (x ⬝ᵥ (Q *ᵥ y)) := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have e2 : y ⬝ᵥ ((Q * R) *ᵥ y) = μ.re * (y ⬝ᵥ (Q *ᵥ y)) + μ.im * (y ⬝ᵥ (Q *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsym : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQSymm, dotProduct_comm]
    have hnn : ∀ z : Fin m → ℝ, 0 ≤ z ⬝ᵥ (Q *ᵥ z) := by
      intro z
      by_cases hzZero3 : z = 0
      · simp [hzZero3]
      · exact le_of_lt (by simpa using hQ.dotProduct_mulVec_pos hzZero3)
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hj0
      apply Complex.ext
      · simpa [x] using congrFun hcon.1 nonzeroIndex
      · simpa [y] using congrFun hcon.2 nonzeroIndex
    have hpos : 0 < x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y) := by
      rcases hxy with h0 | h0
      · have := hQ.dotProduct_mulVec_pos h0
        have := hnn y
        simp at *
        linarith
      · have := hQ.dotProduct_mulVec_pos h0
        have := hnn x
        simp at *
        linarith
    have hEq := (hz x).symm.trans e1
    have h2' := (hz y).symm.trans e2
    have hfin : μ.re * (x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y)) = 0 := by
      linear_combination -hEq - h2' - μ.im * hsym
    exact (mul_eq_zero.mp hfin).resolve_right hpos.ne'

theorem charpoly_root_integral_bounded {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) (r : Matrix (Fin m) (Fin m) ℤ)
    (B : ℕ) (hB : ∀ i j, |r i j| ≤ B)
    (hsk : (r.map (Int.cast : ℤ → ℝ))ᵀ * Q = -(Q * r.map (Int.cast : ℤ → ℝ)))
    (Y : Matrix (Fin m) (Fin m) ℂ) (hY : Y * Y * Y = Y)
    (hc : Y * r.map (Int.cast : ℤ → ℂ) = r.map (Int.cast : ℤ → ℂ) * Y)
    (μ : ℂ) (hμ : μ ∈ (Y * r.map (Int.cast : ℤ → ℂ)).charpoly.roots) :
    IsIntegral ℤ μ ∧ ‖μ‖ ≤ m * B ∧ μ.re = 0 := by
  classical
  set rComplex := r.map (Int.cast : ℤ → ℂ) with hRankAux3
  by_cases h0 : μ = 0
  · subst h0; exact ⟨isIntegral_zero, by simp; positivity, by simp⟩
  have hCharpolyZero : (Y * rComplex).charpoly.eval μ = 0 :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ
  rw [Matrix.eval_charpoly] at hCharpolyZero
  obtain ⟨v, hWitness, hvZero3⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hCharpolyZero
  have hEigen : (Y * rComplex) *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hvZero3
    rw [← hvZero3]; ext i; simp [Matrix.scalar_apply]
  have hInvolution : Y *ᵥ (Y *ᵥ v) = v := by
    have h3 : (Y * Y) *ᵥ ((Y * rComplex) *ᵥ v) = (Y * rComplex) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, show Y * Y * (Y * rComplex) = (Y * Y * Y) * rComplex by
        simp only [Matrix.mul_assoc], hY]
    rw [hEigen, Matrix.mulVec_smul] at h3
    rw [Matrix.mulVec_mulVec]
    exact smul_right_injective (Fin m → ℂ) h0 h3
  have hCommY : rComplex * (Y * Y) = Y * (Y * rComplex) := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, ← hc]
  have hrv : rComplex *ᵥ v = μ • (Y *ᵥ v) := by
    calc rComplex *ᵥ v = rComplex *ᵥ (Y *ᵥ (Y *ᵥ v)) := by rw [hInvolution]
      _ = Y *ᵥ ((Y * rComplex) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, hCommY]
      _ = μ • (Y *ᵥ v) := by rw [hEigen, Matrix.mulVec_smul]
  have hEigen3 : rComplex *ᵥ (Y *ᵥ v) = μ • v := by rw [Matrix.mulVec_mulVec, ← hc, hEigen]
  set wp := v + Y *ᵥ v with hwp
  set wMinus := v - Y *ᵥ v with hw2
  have hp : rComplex *ᵥ wp = μ • wp := by
    simp only [wp, Matrix.mulVec_add, hrv, hEigen3, smul_add]; abel
  have hm : rComplex *ᵥ wMinus = (-μ) • wMinus := by
    simp only [wMinus, Matrix.mulVec_sub, hrv, hEigen3, smul_sub, neg_smul]; abel
  have hTwoV : (2 : ℂ) • v = wp + wMinus := by simp only [wp, wMinus]; rw [two_smul]; abel
  have hw : wp ≠ 0 ∨ wMinus ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2, add_zero] at hTwoV
    exact hWitness ((smul_eq_zero.mp hTwoV).resolve_left two_ne_zero)
  rcases hw with hw | hw
  · exact eigenvalue_integral_bounded_imag Q hQ r B hB hsk μ wp hw hp
  · obtain ⟨h1, h2, h3⟩ := eigenvalue_integral_bounded_imag Q hQ r B hB hsk (-μ) wMinus hw hm
    exact ⟨by simpa using h1.neg, by simpa using h2, by simpa using h3⟩

theorem trace_integral_bounded_imag {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) (r : Matrix (Fin m) (Fin m) ℤ)
    (B : ℕ) (hB : ∀ i j, |r i j| ≤ B)
    (hsk : (r.map (Int.cast : ℤ → ℝ))ᵀ * Q = -(Q * r.map (Int.cast : ℤ → ℝ)))
    (Y : Matrix (Fin m) (Fin m) ℂ) (hY : Y * Y * Y = Y)
    (hc : Y * r.map (Int.cast : ℤ → ℂ) = r.map (Int.cast : ℤ → ℂ) * Y) :
    IsIntegral ℤ (Y * r.map (Int.cast : ℤ → ℂ)).trace ∧
      ‖(Y * r.map (Int.cast : ℤ → ℂ)).trace‖ ≤ m * (m * B) ∧
      (Y * r.map (Int.cast : ℤ → ℂ)).trace.re = 0 := by
  classical
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have hEigenvalues := fun μ hμ => charpoly_root_integral_bounded Q hQ r B hB hsk Y hY hc μ hμ
  have hcard : (Y * r.map (Int.cast : ℤ → ℂ)).charpoly.roots.card = m := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · exact Multiset.sum_induction _ _ (fun a b ha hb => ha.add hb) isIntegral_zero
      (fun x hx => (hEigenvalues x hx).1)
  · calc _ ≤ ((Y * r.map (Int.cast : ℤ → ℂ)).charpoly.roots.map norm).sum := norm_multiset_sum_le _
      _ ≤ ((Y * r.map (Int.cast : ℤ → ℂ)).charpoly.roots.map norm).card • ((m : ℝ) * B) :=
          Multiset.sum_le_card_nsmul _ _ (by
            intro x hx
            obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
            exact (hEigenvalues μ hμ).2.1)
      _ = m * (m * B) := by rw [Multiset.card_map, hcard, nsmul_eq_mul]
  · exact Multiset.sum_induction (fun z : ℂ => z.re = 0) _ (fun a b ha hb => by simp [ha, hb])
      (by simp) (fun x hx => (hEigenvalues x hx).2.2)

open scoped MatrixOrder in
theorem eq_zero_of_skew_trace_sq {m : ℕ} (Q v : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) (hWitness : vᵀ * Q = -(Q * v))
    (h0 : (v * v).trace = 0) : v = 0 := by
  classical
  have hU : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  obtain ⟨y, hy⟩ : ∃ y : Matrix (Fin m) (Fin m) ℝ, Q⁻¹ = star y * y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.inv.posSemidef.nonneg
  have hst : star y = yᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hst] at hy
  have hinv : Q⁻¹ * (vᵀ * Q) = -v := by
    rw [hWitness, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hU, Matrix.one_mul]
  set N := v * yᵀ with hN
  have e1 : v * v = -(yᵀ * (y * vᵀ * Q * v)) := by
    calc v * v = -(Q⁻¹ * (vᵀ * Q)) * v := by rw [hinv, neg_neg]
      _ = -(yᵀ * (y * vᵀ * Q * v)) := by rw [hy]; simp only [Matrix.mul_assoc, neg_mul]
  have e2 : (v * v).trace = -(Nᴴ * Q * N).trace := by
    rw [e1, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.conjTranspose_eq_transpose_of_trivial,
      hN, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hPosSemidef := hQ.posSemidef.conjTranspose_mul_mul_same N
  have hQuadZero : Nᴴ * Q * N = 0 := by
    rw [← hPosSemidef.trace_eq_zero_iff]; linarith
  have hNZero : N = 0 := by
    ext i j
    by_contra hNonzero
    set x : Fin m → ℝ := Pi.single j 1
    have hNxNeZero : N *ᵥ x ≠ 0 := by
      intro h'
      apply hNonzero
      have := congrFun h' i
      simpa [x, Matrix.mulVec_single_one] using this
    have hp := hQ.dotProduct_mulVec_pos hNxNeZero
    have : star (N *ᵥ x) ⬝ᵥ (Q *ᵥ (N *ᵥ x)) = star x ⬝ᵥ ((Nᴴ * Q * N) *ᵥ x) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [this, hQuadZero, Matrix.zero_mulVec, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  calc v = v * (yᵀ * y) * Q := by
        rw [← hy, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hU, Matrix.mul_one]
    _ = N * y * Q := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hNZero, Matrix.zero_mul, Matrix.zero_mul]

theorem trace_gram_det_ne_zero {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosDef) (w : ι → Matrix (Fin m) (Fin m) ℤ)
    (hli : LinearIndependent ℝ (fun k => (w k).map (Int.cast : ℤ → ℝ)))
    (hsk : ∀ k, ((w k).map (Int.cast : ℤ → ℝ))ᵀ * Q = -(Q * (w k).map (Int.cast : ℤ → ℝ))) :
    (Matrix.of fun k l => (w k * w l).trace).det ≠ 0 := by
  classical
  intro hDetZero2
  set b := fun k => (w k).map (Int.cast : ℤ → ℝ) with hb
  set G := Matrix.of fun k l => (w k * w l).trace with hG
  have hDetZero : (G.map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [show G.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix G from rfl,
      ← RingHom.map_det, hDetZero2, map_zero]
  obtain ⟨s, hs, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetZero
  set v := ∑ k, s k • b k with hMulAux
  have hTransSkew : vᵀ * Q = -(Q * v) := by
    simp only [v, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, b, hsk, smul_neg, Finset.sum_neg_distrib]
  have hTraceEq4 : ∀ k l, (b k * b l).trace = ((w k * w l).trace : ℝ) := by
    intro k l
    simp [b, Matrix.trace, Matrix.mul_apply]
  have hEigen14 : ∀ k, ∑ l, ((w k * w l).trace : ℝ) * s l = 0 := by
    intro k
    have := congrFun hMulVecZero k
    simpa [Matrix.mulVec, dotProduct, G] using this
  have hTraceSq : (v * v).trace = 0 := by
    have e : (v * v).trace = ∑ l, ∑ k, s l * (s k * (b k * b l).trace) := by
      simp only [v, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [e]
    rw [Finset.sum_comm]
    calc ∑ k, ∑ l, s l * (s k * (b k * b l).trace)
        = ∑ k, s k * ∑ l, ((w k * w l).trace : ℝ) * s l := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _
          rw [hTraceEq4]; ring
      _ = 0 := by simp [hEigen14]
  have hvZero3 : v = 0 := eq_zero_of_skew_trace_sq Q v hQ hTransSkew hTraceSq
  exact hs (funext ((Fintype.linearIndependent_iff.mp hli) s hvZero3))

theorem exists_denominator_bounds {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Q A : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosDef) (hACube2 : A ^ 3 = -A) (B : ℕ) (w : ι → Matrix (Fin m) (Fin m) ℤ) (t : ι → ℝ)
    (hA : ∑ k, t k • (w k).map (Int.cast : ℤ → ℝ) = A)
    (hli : LinearIndependent ℝ (fun k => (w k).map (Int.cast : ℤ → ℝ)))
    (hB : ∀ k i j, |w k i j| ≤ B) (hc : ∀ k l, w k * w l = w l * w k)
    (hsk : ∀ k, ((w k).map (Int.cast : ℤ → ℝ))ᵀ * Q = -(Q * (w k).map (Int.cast : ℤ → ℝ))) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (((Fintype.card ι).factorial * (m * m * B * B + 1) ^ Fintype.card ι : ℕ) : ℤ) ∧
      ∀ i j, IsIntegral ℤ ((D : ℂ) * (Complex.I * A i j)) ∧ ∀ σ : ℂ ≃+* ℂ,
        ‖σ ((D : ℂ) * (Complex.I * A i j))‖ ≤ (((Fintype.card ι) ^ 2 * ((Fintype.card ι).factorial *
          (m * m * B * B + 1) ^ Fintype.card ι) * (m * (m * B)) * B : ℕ) : ℝ) ∧
        (σ (Complex.I * A i j)).re = 0 := by
  classical
  set n := Fintype.card ι with hn
  set E : ℕ := m * m * B * B with hE
  set F : ℕ := n.factorial * (E + 1) ^ n with hF
  have hMapMul : ∀ M N : Matrix (Fin m) (Fin m) ℤ,
      (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
    fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
  set wComplex : ι → Matrix (Fin m) (Fin m) ℂ := fun k => (w k).map (Int.cast : ℤ → ℂ) with hwAux8
  set X : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => Complex.I * (A i j : ℂ) with hdStep
  set c : ι → ℂ := fun k => Complex.I * (t k : ℂ) with hcd
  have hAEntry : ∀ i j, A i j = ∑ k, t k * (w k i j : ℝ) := by
    intro i j; rw [← hA]; simp [Matrix.sum_apply]
  have hXEntries : ∀ i j, X i j = ∑ k, c k * (w k i j : ℂ) := by
    intro i j; simp only [X, c, Matrix.of_apply, hAEntry, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  have hX : X = ∑ k, c k • wComplex k := by
    ext i j; rw [hXEntries]; simp [wComplex, Matrix.sum_apply]
  have hwc : ∀ k l, wComplex k * wComplex l = wComplex l * wComplex k := by
    intro k l; simp only [wComplex]; rw [← hMapMul, hc, hMapMul]
  have hCommute : ∀ l, X * wComplex l = wComplex l * X := by
    intro l; rw [hX, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.smul_mul, Matrix.mul_smul, hwc]
  set AC : Matrix (Fin m) (Fin m) ℂ := (Complex.ofRealHom).mapMatrix A with hACDef
  have hAC : X = Complex.I • AC := by ext i j; simp [X, AC]
  have hCubeNeg : AC * AC * AC = -AC := by
    have h1 : A * A * A = -A := by rw [← pow_three', hACube2]
    have := congrArg (Complex.ofRealHom).mapMatrix h1
    simpa only [map_mul, map_neg] using this
  have hXCube : X * X * X = X := by
    have hI : Complex.I * (Complex.I * Complex.I) = -Complex.I := by rw [Complex.I_mul_I]; ring
    rw [hAC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCubeNeg, hI, neg_smul_neg]
  set τ : ι → ℂ := fun l => (X * wComplex l).trace with hDiffAt
  set G : Matrix ι ι ℤ := Matrix.of fun k l => (w k * w l).trace with hG2
  have hDetNeZero : G.det ≠ 0 := trace_gram_det_ne_zero Q hQ w hli hsk
  set adj := G.adjugate with hAdjDef
  have hTraceCast : ∀ k l, (wComplex k * wComplex l).trace = (((w k * w l).trace : ℤ) : ℂ) := by
    intro k l; simp only [wComplex]; rw [← hMapMul]; simp [Matrix.trace]
  set gramComplex : Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix G with hGAux8
  have hTauEq : τ = gramComplex *ᵥ c := by
    funext l
    simp only [τ, hX, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, hTraceCast, Matrix.mulVec, dotProduct, gramComplex, RingHom.mapMatrix_apply, Matrix.map_apply,
      G, Matrix.of_apply, eq_intCast]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.trace_mul_comm (w l)]; ring
  have hadj : ∀ k, (G.det : ℂ) * c k = ∑ l, ((adj k l : ℤ) : ℂ) * τ l := by
    have key : gramComplex.adjugate *ᵥ τ = (G.det : ℂ) • c := by
      rw [hTauEq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 1
      rw [hGAux8, ← RingHom.map_det]; simp
    intro k
    have := congrFun key k
    rw [hGAux8, ← RingHom.map_adjugate] at this
    simpa [Matrix.mulVec, dotProduct, adj] using this.symm
  have hXAdjEq : ∀ i j, (G.det : ℂ) * X i j = ∑ k, (∑ l, ((adj k l : ℤ) : ℂ) * τ l) * (w k i j : ℂ) := by
    intro i j
    rw [hXEntries, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [← mul_assoc, hadj]
  have hzint : ∀ z : ℤ, IsIntegral ℤ (z : ℂ) := fun z => by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ z))
  have hTauIntegral : ∀ l, IsIntegral ℤ (τ l) := fun l =>
    (trace_integral_bounded_imag Q hQ (w l) B (hB l) (hsk l) X hXCube (hCommute l)).1
  have hGramBound : ∀ k l, |G k l| ≤ (E : ℤ) := by
    intro k l
    simp only [G, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    calc |∑ i, ∑ j, w k i j * w l j i| ≤ ∑ i, ∑ j, |w k i j * w l j i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          gcongr with i; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((B : ℤ) * B) := by
          gcongr with i _ j _
          rw [abs_mul]
          exact mul_le_mul (hB k i j) (hB l j i) (abs_nonneg _) (by positivity)
      _ = (E : ℤ) := by simp [E]; ring
  have hentry : ∀ (A' : Matrix ι ι ℤ), (∀ i j, |A' i j| ≤ ((E + 1 : ℕ) : ℤ)) →
      |A'.det| ≤ ((F : ℕ) : ℤ) := by
    intro A' hA'
    have := Matrix.det_le (abv := AbsoluteValue.abs) (x := ((E + 1 : ℕ) : ℤ)) (A := A') (by simpa using hA')
    simpa [F, nsmul_eq_mul] using this
  have hDetBound : |G.det| ≤ ((F : ℕ) : ℤ) := hentry G (fun i j => (hGramBound i j).trans (by push_cast; linarith))
  have hAdjBound : ∀ k l, |adj k l| ≤ ((F : ℕ) : ℤ) := by
    intro k l
    rw [hAdjDef, Matrix.adjugate_apply]
    apply hentry
    intro i j
    by_cases hIL : i = l
    · subst hIL
      rw [Matrix.updateRow_self]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]; positivity
    · rw [Matrix.updateRow_ne hIL]
      exact (hGramBound i j).trans (by push_cast; linarith)
  refine ⟨G.det, hDetNeZero, hDetBound, fun i j => ⟨?_, fun σ => ?_⟩⟩
  · have : (G.det : ℂ) * (Complex.I * A i j) = (G.det : ℂ) * X i j := rfl
    rw [this, hXAdjEq]
    refine IsIntegral.sum _ (fun k _ => IsIntegral.mul (IsIntegral.sum _ (fun l _ => ?_)) (hzint _))
    exact (hzint _).mul (hTauIntegral l)
  · set xConj := X.map σ with hMapDef4
    have hws : ∀ l, (wComplex l).map σ = wComplex l := by intro l; ext a b; simp [wComplex]
    have hCubeId : xConj * xConj * xConj = xConj := by
      have := congrArg (σ.toRingHom).mapMatrix hXCube
      simp only [map_mul] at this
      exact this
    have hCommute8 : ∀ l, xConj * wComplex l = wComplex l * xConj := by
      intro l
      have := congrArg (σ.toRingHom).mapMatrix (hCommute l)
      simp only [map_mul] at this
      rw [show (σ.toRingHom).mapMatrix (wComplex l) = wComplex l from hws l] at this
      exact this
    have hστ : ∀ l, σ (τ l) = (xConj * wComplex l).trace := by
      intro l; simp [τ, xConj, Matrix.trace, Matrix.mul_apply, map_sum, map_mul, wComplex]
    have hSigmaTau : ∀ l, ‖σ (τ l)‖ ≤ m * (m * B) ∧ (σ (τ l)).re = 0 := fun l => by
      rw [hστ]; exact (trace_integral_bounded_imag Q hQ (w l) B (hB l) (hsk l) xConj hCubeId (hCommute8 l)).2
    have hSigmaX : σ ((G.det : ℂ) * X i j) = ∑ k, (∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)) * (w k i j : ℂ) := by
      rw [hXAdjEq]; simp [map_sum, map_mul]
    have hDetMul2 : (G.det : ℂ) * (Complex.I * A i j) = (G.det : ℂ) * X i j := rfl
    refine ⟨?_, ?_⟩
    · rw [hDetMul2, hSigmaX]
      calc ‖∑ k, (∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)) * (w k i j : ℂ)‖
          ≤ ∑ k, ‖(∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)) * (w k i j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k : ι, ((n : ℝ) * ((F : ℝ) * (m * (m * B)))) * B := by
            gcongr with k
            rw [norm_mul]
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · calc ‖∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)‖ ≤ ∑ l, ‖((adj k l : ℤ) : ℂ) * σ (τ l)‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ l : ι, (F : ℝ) * (m * (m * B)) := by
                    gcongr with l
                    rw [norm_mul]
                    refine mul_le_mul ?_ (hSigmaTau l).1 (norm_nonneg _) (by positivity)
                    rw [Complex.norm_intCast]; exact_mod_cast hAdjBound k l
                _ = (n : ℝ) * ((F : ℝ) * (m * (m * B))) := by simp [Finset.sum_const, n]
            · rw [Complex.norm_intCast]; exact_mod_cast hB k i j
        _ = (((n ^ 2 * F * (m * (m * B)) * B : ℕ)) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
    · have h1 : (G.det : ℂ) * σ (X i j) = ∑ k, (∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)) * (w k i j : ℂ) := by
        rw [← hSigmaX, map_mul, map_intCast]
      have h2 : (∑ k, (∑ l, ((adj k l : ℤ) : ℂ) * σ (τ l)) * (w k i j : ℂ)).re = 0 := by
        simp [Complex.re_sum, Complex.mul_re, (fun l => (hSigmaTau l).2)]
      rw [← h1] at h2
      have h3 : (G.det : ℝ) * (σ (X i j)).re = 0 := by simpa [Complex.mul_re] using h2
      have h4 : (G.det : ℝ) ≠ 0 := by exact_mod_cast hDetNeZero
      exact (mul_eq_zero.mp h3).resolve_left h4

theorem factorial_bounds_le_pow (m B n : ℕ) (hn : n ≤ m * m) :
    n.factorial * (m * m * B * B + 1) ^ n ≤
        (B + 2) ^ ((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2)) ∧
      n ^ 2 * (n.factorial * (m * m * B * B + 1) ^ n) * (m * (m * B)) * B ≤
        (B + 2) ^ ((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2)) := by
  set M := m * m + 1 with hM
  set β := B + 2 with hβ
  set K := (m * m).factorial * M ^ (M + 3) with hK
  have hM1 : 1 ≤ M := by omega
  have hBetaGeTwo : 2 ≤ β := by omega
  have hnLeM : n ≤ M := by omega
  have h1 : n.factorial ≤ (m * m).factorial := Nat.factorial_le hn
  have h2 : m * m * B * B + 1 ≤ M * β ^ 2 := by
    have : M * β ^ 2 = m * m * B * B + 1 + (4 * m * m * B + 4 * m * m + B * B + 4 * B + 3) := by
      simp only [hM, hβ]; ring
    rw [this]; exact Nat.le_add_right _ _
  have h3 : (m * m * B * B + 1) ^ n ≤ M ^ M * β ^ (2 * M) := by
    calc (m * m * B * B + 1) ^ n ≤ (m * m * B * B + 1) ^ M := Nat.pow_le_pow_right (by omega) hnLeM
      _ ≤ (M * β ^ 2) ^ M := Nat.pow_le_pow_left h2 M
      _ = M ^ M * β ^ (2 * M) := by rw [mul_pow, ← pow_mul, mul_comm 2 M]
  have h5 : m * (m * B) ≤ M * β := by
    have : M * β = m * (m * B) + (2 * m * m + B + 2) := by simp only [hM, hβ]; ring
    rw [this]; exact Nat.le_add_right _ _
  have hKLePow : K ≤ β ^ K := le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hBetaGeTwo K)
  have hF : n.factorial * (m * m * B * B + 1) ^ n ≤ K * β ^ (2 * M + 2) := by
    calc n.factorial * (m * m * B * B + 1) ^ n ≤ (m * m).factorial * (M ^ M * β ^ (2 * M)) :=
          Nat.mul_le_mul h1 h3
      _ ≤ (m * m).factorial * (M ^ (M + 3) * β ^ (2 * M + 2)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = K * β ^ (2 * M + 2) := by rw [hK]; ring
  refine ⟨?_, ?_⟩
  · calc _ ≤ K * β ^ (2 * M + 2) := hF
      _ ≤ β ^ K * β ^ (2 * M + 2) := Nat.mul_le_mul_right _ hKLePow
      _ = _ := by rw [← pow_add]
  · calc n ^ 2 * (n.factorial * (m * m * B * B + 1) ^ n) * (m * (m * B)) * B
        ≤ M ^ 2 * ((m * m).factorial * (M ^ M * β ^ (2 * M))) * (M * β) * β := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hnLeM 2)
            (Nat.mul_le_mul h1 h3)) h5) (by omega)
      _ = K * β ^ (2 * M + 2) := by rw [hK]; ring
      _ ≤ β ^ K * β ^ (2 * M + 2) := Nat.mul_le_mul_right _ hKLePow
      _ = _ := by rw [← pow_add]

theorem complex_structure_algebraic_bound : ComplexStructureAlgebraicBound := by
  intro m
  refine ⟨(m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2), ?_⟩
  intro Q A U B hQ hACube2 hUProp hU
  classical
  obtain ⟨b, hbSub, hSpanEq, hli⟩ := exists_linearIndependent ℝ (Siegel2.intMatrixToReal2 '' U)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m * m := by
    have := hli.fintype_card_le_finrank
    rwa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at this
  have hex : ∀ k : b, ∃ u, u ∈ U ∧ Siegel2.intMatrixToReal2 u = k.1 := fun k => hbSub k.2
  choose w hWMem11 hwk using hex
  have hIndep : LinearIndependent ℝ (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) := by
    have e : (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) = ((↑) : b → SquareMatrix m ℝ) := funext fun k => hwk k
    rw [e]; exact hli
  have hASpan : A ∈ Submodule.span ℝ (Set.range ((↑) : b → SquareMatrix m ℝ)) := by
    rw [Subtype.range_coe, hSpanEq]; exact hUProp
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hASpan
  have hA : ∑ k, t k • (w k).map (Int.cast : ℤ → ℝ) = A := by
    rw [← ht]; apply Finset.sum_congr rfl; intro k _; rw [← hwk k]; rfl
  obtain ⟨D, hD0, hDProp, hfin⟩ := exists_denominator_bounds Q A hQ hACube2 B w t hA hIndep
    (fun k => (hU _ (hWMem11 k)).1) (fun k l => (hU _ (hWMem11 k)).2.1 _ (hWMem11 l)) (fun k => (hU _ (hWMem11 k)).2.2)
  obtain ⟨hb1, hb2⟩ := factorial_bounds_le_pow m B (Fintype.card b) hcard
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD0, ?_, fun i j => ?_⟩
  · have h := hDProp
    rw [← Int.natCast_natAbs] at h
    exact le_trans (by exact_mod_cast h) hb1
  · obtain ⟨hint, hσ⟩ := hfin i j
    have hdc : ((D.natAbs : ℕ) : ℂ) = (D : ℂ) ∨ ((D.natAbs : ℕ) : ℂ) = -(D : ℂ) := by
      rcases Int.natAbs_eq D with h | h
      · left; rw [← Int.cast_natCast, ← h]
      · right
        have h' : ((D.natAbs : ℕ) : ℤ) = -D := by omega
        rw [← Int.cast_natCast, h', Int.cast_neg]
    have hExpBound : Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
        Real.log ((B : ℝ) + 2)) = (((B + 2) ^ ((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2)) : ℕ) : ℝ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; push_cast; ring
    have hz : IsIntegral ℤ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ))) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ ≤
          Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
            Real.log ((B : ℝ) + 2)) := by
      refine ⟨?_, fun σ => ?_⟩
      · rcases hdc with h | h
        · rw [h]; exact hint
        · rw [h, neg_mul]; exact hint.neg
      · have hn : ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ =
            ‖σ ((D : ℂ) * (Complex.I * (A i j : ℂ)))‖ := by
          rcases hdc with h | h
          · rw [h]
          · rw [h, neg_mul, map_neg, norm_neg]
        rw [hn, hExpBound]
        exact le_trans (hσ σ).1 (by exact_mod_cast hb2)
    exact ⟨hz, fun σ => (hσ σ).2⟩

end PureShimura2.SubdataAndModularForms
