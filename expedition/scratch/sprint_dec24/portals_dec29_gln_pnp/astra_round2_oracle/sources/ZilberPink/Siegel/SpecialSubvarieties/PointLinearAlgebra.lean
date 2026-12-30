import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma omL_mul_omR (t u : Pt g) : omL t * omR u = u - t := by
  simp [omL, omR, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma one_eq_split (u D : Pt g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    omR (u + D) * D⁻¹ * omL u - omR u * D⁻¹ * omL (u + D) = 1 := by
  have hl : ∀ X : Pt g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [omR, omL]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma one_add_mul_omR (u D W s : Pt g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + omR u * s * omL u) * omR (u + D) = omR (u + W) * (1 + s * D) := by
  have hWD : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have hkey : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, hWD]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (omR u * s), omL_mul_omR, add_sub_cancel_left]
  simp only [omR, fromRows_mul, hkey, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma omL_mul_one_sub (u D W s : Pt g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    omL (u + D) * (1 - omR u * s * omL u) = (1 + D * s) * omL (u + W) := by
  have hDW : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hkey : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, hDW, Matrix.mul_neg]; abel
  have h1 : omL (u + D) * (omR u * s * omL u) = -(D * s * omL u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, omL_mul_omR, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [omL, mul_fromCols, hkey, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma one_sub_mul_omR (u D W s : Pt g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - omR u * s * omL u) * omR (u + W) = omR (u + D) * (1 - s * W) := by
  have hDW : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hkey : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add hDW.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (omR u * s), omL_mul_omR, add_sub_cancel_left]
  simp only [omR, fromRows_mul, hkey, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma xi_mul_xi (τ₀ s : Pt g) : xi τ₀ s * xi τ₀ s = 0 := by
  simp only [xi, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (omL (bar τ₀)) (omR (bar τ₀)), omL_mul_omR, sub_self]
  simp

private lemma complexStructure_eigen (τ : Pt g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : Pt g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (cx τ) * omR z = c • omR z ∧ omL z * toC (cx τ) = -c • omL z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* Pt g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have hdet : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  have h₁' : ∀ M : Pt g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : Pt g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (cx τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, cx, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : Pt g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : Pt g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, omR, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, omL, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma eq_re_add_im (τ : Pt g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma bar_eq (τ : Pt g) : bar τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [bar]

private lemma mu_mul_omR {τ : Pt g} (hτ : τ ∈ siegel g) : mu τ * omR τ = omR τ := by
  rw [mu, Matrix.smul_mul, (complexStructure_eigen τ hτ.2 I I_mul_I τ (eq_re_add_im τ)).1, smul_smul]
  simp

private lemma mu_mul_omR_bar {τ : Pt g} (hτ : τ ∈ siegel g) : mu τ * omR (bar τ) = -omR (bar τ) := by
  rw [mu, Matrix.smul_mul, (complexStructure_eigen τ hτ.2 (-I) (by simp) (bar τ) (bar_eq τ)).1, smul_smul]
  simp

private lemma omL_bar_mul_mu {τ : Pt g} (hτ : τ ∈ siegel g) : omL (bar τ) * mu τ = omL (bar τ) := by
  rw [mu, Matrix.mul_smul, (complexStructure_eigen τ hτ.2 (-I) (by simp) (bar τ) (bar_eq τ)).2, smul_smul]
  simp

private lemma xi_mul_mu {τ₀ : Pt g} (hτ₀ : τ₀ ∈ siegel g) (s : Pt g) :
    xi τ₀ s * mu τ₀ = xi τ₀ s ∧ mu τ₀ * xi τ₀ s = -xi τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [xi, Matrix.mul_assoc, omL_bar_mul_mu hτ₀]
  · simp only [xi, ← Matrix.mul_assoc, mu_mul_omR_bar hτ₀, Matrix.neg_mul]

private lemma omL_mul_app_mul_omR {τ₀ : Pt g} (hτ₀ : τ₀ ∈ siegel g) (hD : IsUnit (τ₀ - bar τ₀).det)
    (s : Pt g) (hs : IsUnit ((τ₀ - bar τ₀)⁻¹ + s).det) (w : MatrixTensorSquare₂ g ℂ) (hw : Keeps w (siegelChartInverse τ₀ s)) :
    omL τ₀ * (1 - xi τ₀ s) * app w (mu τ₀ + (2 : ℂ) • xi τ₀ s) * (1 + xi τ₀ s) * omR τ₀ = 0 := by
  have hD1 : (τ₀ - bar τ₀) * (τ₀ - bar τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have hD2 : (τ₀ - bar τ₀)⁻¹ * (τ₀ - bar τ₀) = 1 := nonsing_inv_mul _ hD
  have hW1 : ((τ₀ - bar τ₀)⁻¹ + s) * ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have hW2 : ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ * ((τ₀ - bar τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have hτ₀' : bar τ₀ + (τ₀ - bar τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : xi τ₀ s = omR (bar τ₀) * s * omL (bar τ₀) := rfl
  have hτ : siegelChartInverse τ₀ s = bar τ₀ + ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := one_add_mul_omR (bar τ₀) (τ₀ - bar τ₀) _ s hD2 hW2
  have hL := omL_mul_one_sub (bar τ₀) (τ₀ - bar τ₀) _ s hD1 hW1
  have hR' := one_sub_mul_omR (bar τ₀) (τ₀ - bar τ₀) _ s hD1 hW1
  rw [hτ₀', ← hξ, ← hτ] at hR hL hR'
  have hZ : mu τ₀ + (2 : ℂ) • xi τ₀ s = (1 + xi τ₀ s) * mu τ₀ * (1 - xi τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := xi_mul_mu hτ₀ s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, xi_mul_xi, add_zero, two_smul]
    abel
  have hk : omL (siegelChartInverse τ₀ s) * (mu τ₀ + (2 : ℂ) • xi τ₀ s) * omR (siegelChartInverse τ₀ s) = 0 := by
    rw [hZ]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (mu τ₀), mu_mul_omR hτ₀, ← Matrix.mul_assoc (1 + xi τ₀ s), hR]
    simp only [← Matrix.mul_assoc, omL_mul_omR, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + xi τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - bar τ₀) * s) * (omL (siegelChartInverse τ₀ s) * app w (mu τ₀ + (2 : ℂ) • xi τ₀ s) *
        omR (siegelChartInverse τ₀ s)) * (1 + s * (τ₀ - bar τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma app_add (v : MatrixTensorSquare₂ g ℂ) (Y Z : Mat g ℂ) : app v (Y + Z) = app v Y + app v Z := by
  ext i j
  simp [app, mul_add, Finset.sum_add_distrib]

private lemma app_smul (v : MatrixTensorSquare₂ g ℂ) (c : ℂ) (Y : Mat g ℂ) : app v (c • Y) = c • app v Y := by
  ext i j
  simp [app, Finset.mul_sum, mul_left_comm]

private lemma app_sub (v : MatrixTensorSquare₂ g ℂ) (Y Z : Mat g ℂ) : app v (Y - Z) = app v Y - app v Z := by
  ext i j
  simp [app, mul_sub, Finset.sum_sub_distrib]

private lemma app_realMatrixToComplex (v : MatrixTensorSquare₂ g ℤ) (Y : Mat g ℝ) :
    app (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (app (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [app, toC]

private lemma toC_mul (A B : Mat g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma toC_sub (A B : Mat g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma toC_smul (r : ℝ) (A : Mat g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma toC_re_add_im (Y : Mat g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma eq_zero_of_ad {μ Q : Mat g ℂ} {a b : Matrix (SymplecticIndex g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (SymplecticIndex g) ℂ}
    {E : Pt g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have hμQ : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have hQμ : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [hμQ]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, hμQ, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h9 : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have h8 : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h9, one_smul, sub_self]
    exact (smul_eq_zero.1 h8).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, hQμ, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have hbQ : b' * Q = 0 := by
    have h9 : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have h8 : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h9, one_smul, sub_self]
    exact (smul_eq_zero.1 h8).resolve_left (by norm_num)
  have k1 : ∀ X : Mat g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hbQ, Matrix.zero_mul]
  have k2 : ∀ X : Matrix (Fin g) (SymplecticIndex g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have k3 : ∀ X : Matrix (Fin g) (SymplecticIndex g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, k1, k2, k3, Matrix.mul_zero,
        sub_self]

private lemma app_mu_and_mem_slice (h1 : L1) (h3 : L3) (h5 : L5) (h7 : L7) {τ₀ : Pt g}
    (hτ₀ : τ₀ ∈ siegel g) (hD : IsUnit (τ₀ - bar τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : MatrixTensorSquare₂ g ℤ}
    (hN : Nor 𝔥 τ₀) (hA : Adm 𝔥 τ₀) (hP : IsProj 𝔥 N v) :
    app (v.map (Int.cast : ℤ → ℂ)) (mu τ₀) = (N : ℂ) • mu τ₀ ∧ ∀ s : Pt g, s.IsSymm →
      omL τ₀ * (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) * omR τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, hproj⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, hecx⟩ := hproj N v hP
  have hK : ∀ A : Mat g ℝ, app (v.map (Int.cast : ℤ → ℂ)) (toC (cx τ₀) * toC A - toC A * toC (cx τ₀)) =
      toC (cx τ₀) * app (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        app (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (cx τ₀) := by
    intro A
    rw [← toC_mul, ← toC_mul, ← toC_sub, app_realMatrixToComplex, hecx, app_realMatrixToComplex, toC_sub, toC_mul, toC_mul]
  have hcom : ∀ Y : Mat g ℂ, app (v.map (Int.cast : ℤ → ℂ)) (mu τ₀ * Y - Y * mu τ₀) =
      mu τ₀ * app (v.map (Int.cast : ℤ → ℂ)) Y - app (v.map (Int.cast : ℤ → ℂ)) Y * mu τ₀ := by
    intro Y
    have hY := toC_re_add_im Y
    have key : toC (cx τ₀) * Y - Y * toC (cx τ₀) =
        (toC (cx τ₀) * toC (Y.map re) - toC (Y.map re) * toC (cx τ₀)) +
          I • (toC (cx τ₀) * toC (Y.map im) - toC (Y.map im) * toC (cx τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have hKY : app (v.map (Int.cast : ℤ → ℂ)) (toC (cx τ₀) * Y - Y * toC (cx τ₀)) =
        toC (cx τ₀) * app (v.map (Int.cast : ℤ → ℂ)) Y - app (v.map (Int.cast : ℤ → ℂ)) Y * toC (cx τ₀) := by
      rw [key, app_add, app_smul, hK, hK]
      conv_rhs => rw [hY, app_add, app_smul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [mu, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, app_smul, hKY, smul_sub]
  have hmu : app (v.map (Int.cast : ℤ → ℂ)) (mu τ₀) = (N : ℂ) • mu τ₀ := by
    rw [mu, app_smul, app_realMatrixToComplex, heN _ hA.2.2, toC_smul, smul_comm, Complex.ofReal_natCast]
  refine ⟨hmu, fun s hs h => ?_⟩
  have hμμ : mu τ₀ * mu τ₀ = 1 := by
    have hm1 : toC (-1 : Mat g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [mu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← toC_mul, ((h1 g).1 τ₀ hτ₀).1, hm1]
    simp
  obtain ⟨hξμ, hμξ⟩ := xi_mul_mu hτ₀ s
  have had : mu τ₀ * xi τ₀ s - xi τ₀ s * mu τ₀ = (-2 : ℂ) • xi τ₀ s := by
    rw [hμξ, hξμ]; module
  have hvad : mu τ₀ * app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) * mu τ₀ =
      (-2 : ℂ) • app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) := by
    rw [← hcom, had, app_smul]
  have hQ : mu τ₀ * (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) -
      (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) * mu τ₀ =
        -((2 : ℂ) • (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s)) := by
    have e : mu τ₀ * (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) -
        (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) * mu τ₀ =
        (mu τ₀ * app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) * mu τ₀) -
          (N : ℂ) • (mu τ₀ * xi τ₀ s - xi τ₀ s * mu τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, hvad, had]
    module
  have hsplit : omR τ₀ * (τ₀ - bar τ₀)⁻¹ * omL (bar τ₀) - omR (bar τ₀) * (τ₀ - bar τ₀)⁻¹ * omL τ₀ = 1 := by
    have := one_eq_split (bar τ₀) (τ₀ - bar τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : bar τ₀ + (τ₀ - bar τ₀) = τ₀ := by abel
    rwa [hb] at this
  have hvξ : app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) = (N : ℂ) • xi τ₀ s :=
    sub_eq_zero.1 (eq_zero_of_ad hμμ hQ (mu_mul_omR_bar hτ₀) (omL_bar_mul_mu hτ₀) hsplit h)
  have happ : app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) =
      toC (app (v.map (Int.cast : ℤ → ℝ)) ((xi τ₀ s).map re)) +
        I • toC (app (v.map (Int.cast : ℤ → ℝ)) ((xi τ₀ s).map im)) := by
    conv_lhs => rw [toC_re_add_im (xi τ₀ s)]
    rw [app_add, app_smul, app_realMatrixToComplex, app_realMatrixToComplex]
  have hent : ∀ i j, app (v.map (Int.cast : ℤ → ℝ)) ((xi τ₀ s).map re) i j = N * (xi τ₀ s).map re i j ∧
      app (v.map (Int.cast : ℤ → ℝ)) ((xi τ₀ s).map im) i j = N * (xi τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans hvξ) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : Mat g ℝ, (∀ i j, app (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ rs 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • app (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : xi τ₀ s ∈ cs 𝔥 := by
    rw [toC_re_add_im (xi τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (hent i j).1, hmem _ fun i j => (hent i j).2⟩
  exact (((h7 g τ₀ hτ₀).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem WeaklySpecialDomains.siegel_point_linear_algebra_of : L1 → L3 → L5 → L6 → L7 → SpecialDomainsAdmissible → T1c := by
  intro h1 h3 h5 h6 h7 h11 g τ₀ hτ₀
  obtain ⟨hco, hunco, hco0, -⟩ := h6 g τ₀ hτ₀
  have hD : IsUnit (τ₀ - bar τ₀).det := by
    have h0 : (0 : Pt g) ∈ disc τ₀ := by rw [← hco0]; exact (hco τ₀ hτ₀).1
    have h := (hunco 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨xi_mul_mu hτ₀, fun s hs w hw =>
    omL_mul_app_mul_omR hτ₀ hD s (isUnit_iff_ne_zero.2 (hunco s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact app_mu_and_mem_slice h1 h3 h5 h7 hτ₀ hD ((h11 g τ₀).2.1 𝔥 hA).1 hA hP

end SiegelZilberPink
