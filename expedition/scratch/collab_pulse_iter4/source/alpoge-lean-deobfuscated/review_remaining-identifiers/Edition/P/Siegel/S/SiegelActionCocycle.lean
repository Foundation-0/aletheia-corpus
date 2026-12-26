/- Reading edition
Establishes that integral symplectic matrices act on the Siegel space by fractional linear
maps preserving symmetry, with the denominator satisfying the cocycle relation and the
action analytic in coordinates.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private def actionNumerator (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) : CoordinateFamily g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma sym_projectiveChart (τ : CoordinateFamily g) (hτ : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, upperTriangularCoords, h]
  · simp only [sym, upperTriangularCoords, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma projectiveChart_sym (v : Point3 g) : upperTriangularCoords (sym v) = v := by
  funext p
  simp [sym, upperTriangularCoords, p.2]

private lemma sym_isSymm2 (v : Point3 g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma cast_mul_fromRows (γ : SubFamily g) (τ : CoordinateFamily g) :
    repMatrix ℂ γ * fromRows τ (1 : CoordinateFamily g) = fromRows (actionNumerator γ.1 τ) (den γ.1 τ) := by
  unfold repMatrix
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, actionNumerator]

private lemma symplectic_transpose_J_mul (γ : SubFamily g) :
    (repMatrix ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * repMatrix ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [repMatrix] using h

private lemma fromRows_transpose_J_mul (X N : CoordinateFamily g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma den_transpose_mul_num_symm (γ : SubFamily g) (τ : CoordinateFamily g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * actionNumerator γ.1 τ = (actionNumerator γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := fromRows_transpose_J_mul (actionNumerator γ.1 τ) (den γ.1 τ)
  rw [← cast_mul_fromRows, transpose_mul] at e1
  set P := fromRows τ (1 : CoordinateFamily g)
  set G := repMatrix ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, symplectic_transpose_J_mul, fromRows_transpose_J_mul, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma siegelAction_isSymm (γ : SubFamily g) (τ : CoordinateFamily g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (act2 γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := den_transpose_mul_num_symm γ τ hτ
  change (actionNumerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = actionNumerator γ.1 τ * (den γ.1 τ)⁻¹
  calc (actionNumerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((actionNumerator γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * actionNumerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = actionNumerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma action_fromRows_eq (γ : SubFamily g) (τ : CoordinateFamily g) (hN : (den γ.1 τ).det ≠ 0) :
    repMatrix ℂ γ * fromRows τ (1 : CoordinateFamily g) = fromRows (act2 γ.1 τ) (1 : CoordinateFamily g) * den γ.1 τ := by
  rw [cast_mul_fromRows, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (actionNumerator γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma repMatrix_mul (γ' γ : SubFamily g) : repMatrix ℂ (γ' * γ) = repMatrix ℂ γ' * repMatrix ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma mul_action_fromRows_eq (γ' γ : SubFamily g) (τ : CoordinateFamily g) (hN : (den γ.1 τ).det ≠ 0) :
    repMatrix ℂ (γ' * γ) * fromRows τ (1 : CoordinateFamily g) =
      fromRows (actionNumerator γ'.1 (act2 γ.1 τ) * den γ.1 τ) (den γ'.1 (act2 γ.1 τ) * den γ.1 τ) := by
  rw [repMatrix_mul, Matrix.mul_assoc, action_fromRows_eq γ τ hN, ← Matrix.mul_assoc,
    cast_mul_fromRows, fromRows_mul]

private lemma analyticOn_sym (s : Set (Point3 g)) : matrixAnalyticOn ℂ (fun w : Point3 g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma analyticOn_affine_sym (hU : hNeg) (M K : CoordinateFamily g) (s : Set (Point3 g)) :
    matrixAnalyticOn ℂ (fun w : Point3 g => M * sym w + K) s := by
  have hM : matrixAnalyticOn ℂ (fun _ : Point3 g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (Point3 g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (analyticOn_sym s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma analyticAt_siegelAction (hU : hNeg) (γ : SubFamily g) (v : Point3 g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (act5 γ) v := by
  have hX := analyticOn_affine_sym hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := analyticOn_affine_sym hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (Point3 g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (Point3 g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem action_cocycle_from_calculus : ActionCocycleFromCalculus := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : act2 (1 : SubFamily g).1 (sym v) = sym v := by
      have e : ((1 : SubFamily g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [act2, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [act5, h1, projectiveChart_sym]
  have hsym : sym (act5 γ v) = act2 γ.1 (sym v) :=
    sym_projectiveChart _ (siegelAction_isSymm γ _ (sym_isSymm2 v) hN)
  refine ⟨analyticAt_siegelAction hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact action_fromRows_eq γ (sym v) hN
  · have e := mul_action_fromRows_eq γ' γ (sym v) hN
    rw [cast_mul_fromRows] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show upperTriangularCoords _ = upperTriangularCoords (act2 γ'.1 (sym (act5 γ v)))
    rw [hsym]
    congr 1
    change actionNumerator (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      actionNumerator γ'.1 (act2 γ.1 (sym v)) * (den γ'.1 (act2 γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end Siegel2.AnalyticUniformization
