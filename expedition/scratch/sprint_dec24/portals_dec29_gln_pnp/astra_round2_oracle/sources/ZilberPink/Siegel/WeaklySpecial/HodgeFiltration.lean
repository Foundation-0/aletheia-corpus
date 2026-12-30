import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.SpecialDomains
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex

variable {g : ℕ}

private lemma realMatrixToComplex_mul (A B : Mat g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev conjMat (g : ℕ) : Mat g ℂ →+* Mat g ℂ := (starRingEnd ℂ).mapMatrix

private lemma cancel_two {A B : Mat g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma cancel_four {A B : Mat g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  cancel_two (cancel_two (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma pair_facts (L : Mat g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma keeps_of_comm (L : Mat g ℂ) (E : Mat g ℂ →ₗ[ℂ] Mat g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, hLR, -⟩ := pair_facts L hL
  have hL' : ∀ Z : Mat g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : Mat g ℂ := 1 + 1 - L with hRdef
  have hA : ∀ Y : Mat g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [hRdef]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : Mat g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [hRdef]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have hEA : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply cancel_two
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have hEB : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply cancel_two
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← hEA, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have hXL : X * L = X + X := by
    have h := hX2
    rw [hRdef, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [hRdef, mul_assoc, hXL]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have hE4 : E X + E X + E X + E X = R * E X * L := by
    rw [← hEB, h4, map_add, map_add, map_add]
  constructor
  · apply cancel_four
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, hE4, ← mul_assoc,
      ← mul_assoc, hLR, zero_mul, zero_mul]
  · apply cancel_four
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, hE4, mul_assoc, hLR, mul_zero]

private lemma comm_of_keeps (L : Mat g ℂ) (E : Mat g ℂ →ₗ[ℂ] Mat g ℂ) (hL : L * L = L + L)
    (hσL : conjMat g L = 1 + 1 - L) (hσE : ∀ X, conjMat g (E X) = E (conjMat g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, hRR, hLR, hRL⟩ := pair_facts L hL
  have hL' : ∀ Z : Mat g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : Mat g ℂ := 1 + 1 - L with hRdef
  have hR' : ∀ Z : Mat g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, hRR, add_mul]
  have hLR' : ∀ Z : Mat g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, hLR, zero_mul]
  have hRL' : ∀ Z : Mat g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, hRL, zero_mul]
  have hσσ : ∀ X, conjMat g (conjMat g X) = X := fun X => by ext i j; simp [conjMat]
  have hσR : conjMat g R = L := by rw [hRdef, map_sub, map_add, map_one, hσL, hRdef]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, hLR, zero_mul, zero_mul])
    (by rw [mul_assoc, hLR, mul_zero])
  have hS := h1 (R * conjMat g X * L) (by rw [← mul_assoc, ← mul_assoc, hLR, zero_mul, zero_mul])
    (by rw [mul_assoc, hLR, mul_zero])
  have hT : E (L * X * R) = conjMat g (E (R * conjMat g X * L)) := by
    rw [hσE, map_mul (conjMat g), map_mul (conjMat g), hσR, hσL, hσσ]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (conjMat g) hS.1
    rw [map_mul, map_zero, hσL] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (conjMat g) hS.2
    rw [map_mul, map_zero, hσR] at h
    rw [hT, h]
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : Mat g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have hX0a : L * X₀ * R = 0 := by
    rw [hX₀]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hRR, hLR', hL', zero_mul]
    abel
  have hX0b : R * X₀ * L = 0 := by
    rw [hX₀]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, hRL', hR', zero_mul]
    abel
  have hz1 : L * E X₀ * R = 0 := h0 X₀ hX0a
  have hz2 : R * E X₀ * L = 0 := by
    have hc : conjMat g (R * X₀ * L) = L * conjMat g X₀ * R := by rw [map_mul, map_mul, hσR, hσL]
    have h := h0 (conjMat g X₀) (by rw [← hc, hX0b, map_zero])
    rw [← hσE] at h
    have h' := congrArg (conjMat g) h
    rwa [map_mul, map_mul, hσL, hσR, hσσ, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply cancel_two
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, hz1, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have hnL : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [hX₀]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have hE4 : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← hE4, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [hRdef]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply cancel_four
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, hnL, hn2, hz]
  abel

private lemma smul_fromCols' (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma smul_fromRows' (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma row_mul_blocks (X Y Yi : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * Yi = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * Yi) (-(Y + X * Yi * X)) Yi (-(Yi * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (Yi * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [smul_fromCols']
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma blocks_mul_col (X Y Yi : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Yi * Y = 1) :
    fromBlocks (X * Yi) (-(Y + X * Yi * X)) Yi (-(Yi * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Yi * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [smul_fromRows']
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma one_add_smul_blocks (X Y Yi : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * Yi = 1) (h₂ : Yi * Y = 1) :
    1 + s • fromBlocks (X * Yi) (-(Y + X * Yi * X)) Yi (-(Yi * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • Yi) (-(s • (Yi * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (Yi * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma hodge_blocks (τ : Pt g) (hτ : τ ∈ siegel g) :
    omL τ * toC (cx τ) = -I • omL τ ∧ toC (cx τ) * omR τ = I • omR τ ∧
    (∃ M : Matrix (SymplecticIndex g) (Fin g) ℂ, 1 + I • toC (cx τ) = M * omL τ) ∧
    (∃ K : Matrix (Fin g) (SymplecticIndex g) ℂ, 1 - I • toC (cx τ) = omR τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have hdet : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ hdet, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ hdet, Matrix.map_one _ ofReal_zero ofReal_one]
  have hτxy : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have hJ : toC (cx τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, cx, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : omL τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [omL, ← hτxy]
  have hP : omR τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [omR, ← hτxy]
  have hII : I * I = -1 := I_mul_I
  have hnII : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, hQ]; exact row_mul_blocks _ _ _ I hII h₁
  · rw [hJ, hP]; exact blocks_mul_col _ _ _ I hII h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [hJ, one_add_smul_blocks _ _ _ I hII h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := one_add_smul_blocks (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) hnII h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [hJ, this, hP]
    simp only [neg_smul]

private lemma filt_iff (Q : Matrix (Fin g) (SymplecticIndex g) ℂ) (P : Matrix (SymplecticIndex g) (Fin g) ℂ) (Jc : Mat g ℂ)
    (hQJ : Q * Jc = -I • Q) (hJP : Jc * P = I • P)
    (hL : ∃ M : Matrix (SymplecticIndex g) (Fin g) ℂ, 1 + I • Jc = M * Q)
    (hR : ∃ K : Matrix (Fin g) (SymplecticIndex g) ℂ, 1 - I • Jc = P * K) (W : Mat g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • Jc) * W * (1 - I • Jc) = 0) ∧
    (Q * W = 0 ↔ (1 + I • Jc) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • Jc) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have hQL : Q * (1 + I • Jc) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hQJ, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have hRP : (1 - I • Jc) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • Jc) * W * (1 - I • Jc)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • Jc) * W * (1 - I • Jc)) * P = Q * (1 + I • Jc) * W * ((1 - I • Jc) * P) by
        simp only [Matrix.mul_assoc], hQL, hRP]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • Jc) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, hQL, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • Jc) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, hRP, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def appLin (v : MatrixTensorSquare₂ g ℂ) : Mat g ℂ →ₗ[ℂ] Mat g ℂ where
  toFun := app v
  map_add' A B := by ext i j; simp [app, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [app, Finset.mul_sum, mul_left_comm]

private lemma realMatrixToComplex_sub (A B : Mat g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma realMatrixToComplex_injective : Function.Injective (toC : Mat g ℝ → Mat g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma re_add_im_mat (X : Mat g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma app_realMatrixToComplex (v : MatrixTensorSquare₂ g ℤ) (U : Mat g ℝ) :
    appLin (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (app (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [appLin, app, toC]

private lemma comm_transfer (v : MatrixTensorSquare₂ g ℤ) (J : Mat g ℝ) :
    (∀ X, appLin (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * appLin (v.map (Int.cast : ℤ → ℂ)) X -
        appLin (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, app (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * app (v.map (Int.cast : ℤ → ℝ)) Y - app (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have hLX : ∀ X : Mat g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : Mat g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [realMatrixToComplex_sub, realMatrixToComplex_mul, realMatrixToComplex_mul]
  have hsplit : ∀ A B : Mat g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [hLX, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (Mat g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, app_realMatrixToComplex] at h'
    exact realMatrixToComplex_injective h'
  · intro h X
    congr 1
    rw [re_add_im_mat X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, app_realMatrixToComplex, app_realMatrixToComplex,
      app_realMatrixToComplex, app_realMatrixToComplex, hsplit, hD, hD, h, h]

theorem filtrationPreservingCriterion_holds : FiltrationPreservingCriterion := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := cx τ with hJdef
  set E := appLin (v.map (Int.cast : ℤ → ℂ)) with hEdef
  set L : Mat g ℂ := 1 + I • toC J with hLdef
  have hJJ : J * J = -1 := ((L1_holds g).1 τ hτ).1
  have hJc : toC J * toC J = -1 := by
    rw [← realMatrixToComplex_mul, hJJ]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [hLdef, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hJc,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : Mat g ℂ) = 1 - I • toC J := by rw [hLdef]; abel
  have hσL : conjMat g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [hLdef, toC, conjMat, Matrix.one_apply]; ring
  have hσE : ∀ X, conjMat g (E X) = E (conjMat g X) := by
    intro X; ext i j; simp [hEdef, appLin, app, conjMat]
  obtain ⟨hQJ, hJP, hM, hK⟩ := hodge_blocks τ hτ
  have hf1 : ∀ W, (omL τ * W * omR τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (filt_iff _ _ _ hQJ hJP hM hK W).1
  have hf2 : ∀ W, (omL τ * W = 0 ↔ L * W = 0) := fun W => (filt_iff _ _ _ hQJ hJP hM hK W).2.1
  have hf3 : ∀ W, (W * omR τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (filt_iff _ _ _ hQJ hJP hM hK W).2.2
  have hK0 : Keeps (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [Keeps, hf1, hf2, hf3]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (L5_holds g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (comm_transfer v J).1 (comm_of_keeps L E hL2 hσL hσE h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have hEY := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • app (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, hEY, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact keeps_of_comm L E hL2 ((comm_transfer v J).2 ((L5_holds g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end SiegelZilberPink
