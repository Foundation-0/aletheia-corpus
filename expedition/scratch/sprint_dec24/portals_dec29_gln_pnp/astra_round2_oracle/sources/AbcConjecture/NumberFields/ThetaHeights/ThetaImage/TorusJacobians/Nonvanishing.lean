module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private def valueDerivMatrix (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem apply_mulVec_single (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have hv : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def optionBlock (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem det_optionBlock (A : Matrix (Fin g) (Fin g) ℂ) : (optionBlock A).det = A.det := by
  rw [optionBlock, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem det_valueDerivMatrix_eq_zero (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (valueDerivMatrix f z).det = 0) :
    (valueDerivMatrix h (A *ᵥ z)).det = 0 := by
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ w, L w = A *ᵥ w := fun w => rfl
  have hderiv : ∀ s, (fderiv ℂ (h s) (A *ᵥ z)).comp L =
      ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z) := by
    intro s
    have h1 : HasFDerivAt (fun w => h s (L w)) ((fderiv ℂ (h s) (A *ᵥ z)).comp L) z :=
      (hh s).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ζ s * (e w * f s w))
        (ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z)) z :=
      (he.hasFDerivAt.mul (hf s).hasFDerivAt).const_mul (ζ s)
    have hfun : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [hfun] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have hmat : valueDerivMatrix h (A *ᵥ z) * optionBlock A =
      diagonal ζ * (valueDerivMatrix f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [valueDerivMatrix, optionBlock, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, apply_mulVec_single] at hj
      simp [valueDerivMatrix, optionBlock, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have hdet := congrArg Matrix.det hmat
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, det_optionBlock] at hdet
  exact (mul_eq_zero.mp hdet).resolve_right hA.ne_zero

private theorem differentiableAt_thetaFunction (hSm : ThetaFunctionSmooth) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (c : Characteristic g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => thetaFunction M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := hSm g M τ hτ
  have hmem : Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : SiegelIndex g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : SiegelIndex g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, siegelChart] using this

private theorem differentiable_factor (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem zJacobianNonvanishingOf_holds : ZJacobianNonvanishingOf := by
  intro hS hR hT hSm hZ g
  obtain ⟨c, hc, hred⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hZ g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, hγred⟩ := hred τ hτ
  have hγτ : Siegel (symplecticAction γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, htr⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, hform⟩ := htr τ hτ
  obtain ⟨J, hJ⟩ := hM₁ M hle _ hγτ hγred (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => hJ ?_⟩
  exact det_valueDerivMatrix_eq_zero (fun u w => thetaFunction M τ w (π.symm (J u)))
    (fun u w => thetaFunction M (symplecticAction γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => differentiableAt_thetaFunction hSm hτ _ z)
    (fun u => differentiableAt_thetaFunction hSm hγτ _ _)
    ((differentiable_factor s N) z)
    (fun u w => by
      have hw := hform w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end AbcNumberFields.ThetaHeights
