module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private def levelVector (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def levelExponent (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (levelVector N p ⬝ᵥ τ *ᵥ levelVector N p)) -
    2 * Real.pi * I * (levelVector N p ⬝ᵥ z)

private lemma natCast_smul_latticePoint (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • latticePoint τ p q =
      latticePoint τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [latticePoint, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma thetaVector_add_level (hQ : ThetaQuasiPeriodic) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    thetaFunctionVector N τ (z + (N : ℂ) • latticePoint τ p q) =
      exp (levelExponent N τ p z) • thetaFunctionVector N τ z := by
  funext c
  simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
  rw [natCast_smul_latticePoint, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (levelVector N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [levelVector, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, levelExponent]
  unfold levelVector
  push_cast
  ring

private lemma differentiable_affine (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma exists_eq_add_two_smul (hI : ThetaMapInjectiveTwo) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : Siegel τ) (h : ThetaProportional 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • latticePoint τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem thetaFactorQuadraticTwoOf_holds : ThetaFactorQuadraticTwoOf := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' hprop
  have h2 : (0 : ℕ) < 2 := by norm_num
  have h22 : 2 ∣ 2 := dvd_refl 2
  have hN0 : (2 : ℕ) ≠ 0 := by norm_num
  choose κ hκ0 hκ using hprop
  have hθ : ∀ z, thetaFunctionVector 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 h22 hτ
  have hcomp : ∀ z c, thetaFunction 2 τ z c ≠ 0 →
      κ z = thetaFunction 2 τ' (R *ᵥ z + b) c / thetaFunction 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, thetaFunction 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have hev : ∀ᶠ z in nhds z0, thetaFunction 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => thetaFunction 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (differentiable_affine R b)) z0
    have hden : DifferentiableAt ℂ (fun z => thetaFunction 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • latticePoint τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        thetaFunctionVector 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • latticePoint τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • latticePoint τ p q) * exp (levelExponent 2 τ p z) / κ z) •
          thetaFunctionVector 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • latticePoint τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • latticePoint τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, thetaVector_add_level hQ hN0 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [hκ0 z]
    obtain ⟨p', q', hpq⟩ := exists_eq_add_two_smul hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • latticePoint τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (hκ0 _) (exp_ne_zero _)) (hκ0 0), hshift 0⟩
    have hRl : R *ᵥ (((2 : ℕ) : ℂ) • latticePoint τ p q) =
        ((2 : ℕ) : ℂ) • latticePoint τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (levelVector 2 p' ᵥ* R) +
        (2 * Real.pi * I) • levelVector 2 p,
      -(Real.pi * I * (levelVector 2 p' ⬝ᵥ τ' *ᵥ levelVector 2 p')) -
        2 * Real.pi * I * (levelVector 2 p' ⬝ᵥ b) +
        Real.pi * I * (levelVector 2 p ⬝ᵥ τ *ᵥ levelVector 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [hRl, thetaVector_add_level hQ hN0 hτ'.1] at hz
    have hsc := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 h22 hτ') hz
    have hkey : κ (z + ((2 : ℕ) : ℂ) • latticePoint τ p q) =
        exp (levelExponent 2 τ' p' (R *ᵥ z + b) - levelExponent 2 τ p z) * κ z := by
      rw [exp_sub, hsc]
      field_simp [hκ0 z, exp_ne_zero]
    rw [hkey]
    congr 2
    simp only [levelExponent, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, hAl⟩ := hE g 2 τ κ h2 hτ hdiff hκ0 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, hAl z]⟩

end AbcNumberFields.ThetaHeights
