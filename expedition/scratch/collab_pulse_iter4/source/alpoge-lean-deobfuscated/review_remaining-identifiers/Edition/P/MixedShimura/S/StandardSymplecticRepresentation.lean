/- Reading edition
Shows integral symplectic matrices preserve the standard form J after casting to ℝ, and
builds the polynomial matrix for multiplication by −J used to derive the standard
representation statement.
-/

import Mathlib
import P.MixedShimura.M.MonodromyRepresentationStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.StandardSymplecticRep
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

theorem inv_mul_cast {g : ℕ} (γ : SubFamily g) : repMatrix ℝ γ⁻¹ * repMatrix ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : SubFamily g) : MatrixFamily g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : SubFamily g) : MatrixFamily g ℤ) * (γ : MatrixFamily g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : SubFamily g) : MatrixFamily g ℤ) * (γ : MatrixFamily g ℤ) = ((γ⁻¹ * γ : SubFamily g) : MatrixFamily g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem J_int_cast_eq_real (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem symplectic_preserves_J {g : ℕ} (γ : SubFamily g) : (repMatrix ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * repMatrix ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : MatrixFamily g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : MatrixFamily g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : MatrixFamily g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have hJCast : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := J_int_cast_eq_real g
  rw [hJCast] at h2
  exact h2

def symplecticPoly (g : ℕ) : hNLeMul3 g → hNLeMul3 g → MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem eval_negJ_poly {g : ℕ} (J : MatrixFamily g ℝ) : evalAtMatrix (symplecticPoly g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [evalAtMatrix, symplecticPoly, Matrix.mul_apply, map_sum]

theorem standard_rep_from_inputs : StandardRepsFromInputs := by
  intro u1 hFirstCond hSecondCond hThirdCond g
  have hSqNegOne : ∀ v ∈ heightSubmodule g, imagPartMatrix v * imagPartMatrix v = -1 := fun v hWitness => (hFirstCond g (sym v) hWitness).2.1.1
  have hpos : ∀ v ∈ heightSubmodule g, (-(Matrix.J (Fin g) ℝ * imagPartMatrix v)).PosDef := fun v hWitness => (hFirstCond g (sym v) hWitness).2.1.2.2
  refine ⟨⟨EquivariantPositiveMetric.mk (MonoidHom.mk (OneHom.mk (fun γ : SubFamily g => (γ : MatrixFamily g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (symplecticPoly g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨EquivariantPositiveMetric.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v hWitness
    rw [eval_negJ_poly, neg_mul]
    exact hpos v hWitness
  · intro γ v hWitness
    change (repMatrix ℝ γ)ᵀ * evalAtMatrix (symplecticPoly g) (imagPartMatrix (act5 γ v)) * repMatrix ℝ γ = evalAtMatrix (symplecticPoly g) (imagPartMatrix v)
    rw [eval_negJ_poly, eval_negJ_poly, ((hSecondCond g).2.2 γ).2 v hWitness]
    unfold conjAction3
    have e : (repMatrix ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (repMatrix ℝ γ * imagPartMatrix v * repMatrix ℝ γ⁻¹)) * repMatrix ℝ γ =
        -((repMatrix ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * repMatrix ℝ γ) * imagPartMatrix v * (repMatrix ℝ γ⁻¹ * repMatrix ℝ γ) := by noncomm_ring
    rw [e, symplectic_preserves_J, inv_mul_cast, mul_one]
  · intro v hWitness w
    have hf : ∀ y, evalAtMatrix (symplecticPoly g) (imagPartMatrix y) = -Matrix.J (Fin g) ℝ * imagPartMatrix y := fun y => eval_negJ_poly _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (Point3 g) (heightSubmodule g)).1 (hNLeMul3 g) (hNLeMul3 g) (hNLeMul3 g) (fun _ => -Matrix.J (Fin g) ℝ) imagPartMatrix
      (fun i j => analyticOnNhd_const) (hSecondCond g).2.1
    rw [hd v hWitness w, (hThirdCond g v hWitness w).1]
    have h0 : hNoPrimeFactor ℝ (fun _ : Point3 g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [hNoPrimeFactor]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * hNoPrimeFactor ℝ imagPartMatrix v w = -Matrix.J (Fin g) ℝ * imagPartMatrix v * -(imagPartMatrix v * hNoPrimeFactor ℝ imagPartMatrix v w)
    have e : -Matrix.J (Fin g) ℝ * imagPartMatrix v * -(imagPartMatrix v * hNoPrimeFactor ℝ imagPartMatrix v w) =
        Matrix.J (Fin g) ℝ * (imagPartMatrix v * imagPartMatrix v) * hNoPrimeFactor ℝ imagPartMatrix v w := by noncomm_ring
    rw [e, hSqNegOne v hWitness]
    noncomm_ring
  · exact eval_negJ_poly _ |>.trans (neg_mul _ _)
  · intro v _
    have : evalAtMatrix (g := g) (fun _ _ : Unit => (1 : MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ)) (imagPartMatrix v) = 1 := by
      ext i j
      simp [evalAtMatrix, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [evalAtMatrix]
  · intro v _ w
    simp [evalAtMatrix, hNoPrimeFactor] <;> rfl

end MixedShimura2.AnalyticUniformization.StandardSymplecticRep
