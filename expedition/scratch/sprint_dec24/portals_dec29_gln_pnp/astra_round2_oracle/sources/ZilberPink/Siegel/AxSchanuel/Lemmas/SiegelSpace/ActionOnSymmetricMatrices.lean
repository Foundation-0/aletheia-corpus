import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private def numerator (γ : Mat g ℤ) (τ : Pt g) : Pt g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma sym_upperTriangleCoords (τ : Pt g) (hτ : τ.IsSymm) : sym (upperTriangleCoords τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, upperTriangleCoords, h]
  · simp only [sym, upperTriangleCoords, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma upperTriangleCoords_sym (v : SymmetricCoordinateSpace g) : upperTriangleCoords (sym v) = v := by
  funext p
  simp [sym, upperTriangleCoords, p.2]

private lemma sym_isSymm (v : SymmetricCoordinateSpace g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma map_mul_fromRows (γ : Sp g) (τ : Pt g) :
    spR ℂ γ * fromRows τ (1 : Pt g) = fromRows (numerator γ.1 τ) (den γ.1 τ) := by
  unfold spR
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, numerator]

private lemma transpose_mul_J_mul (γ : Sp g) :
    (spR ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * spR ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [spR] using h

private lemma form_fromRows (X N : Pt g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma den_transpose_mul (γ : Sp g) (τ : Pt g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * numerator γ.1 τ = (numerator γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := form_fromRows (numerator γ.1 τ) (den γ.1 τ)
  rw [← map_mul_fromRows, transpose_mul] at e1
  set P := fromRows τ (1 : Pt g)
  set G := spR ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, transpose_mul_J_mul, form_fromRows, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma act_isSymm (γ : Sp g) (τ : Pt g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (act γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := den_transpose_mul γ τ hτ
  change (numerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = numerator γ.1 τ * (den γ.1 τ)⁻¹
  calc (numerator γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((numerator γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * numerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = numerator γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma map_mul_fromRows_act (γ : Sp g) (τ : Pt g) (hN : (den γ.1 τ).det ≠ 0) :
    spR ℂ γ * fromRows τ (1 : Pt g) = fromRows (act γ.1 τ) (1 : Pt g) * den γ.1 τ := by
  rw [map_mul_fromRows, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (numerator γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma spR_mul (γ' γ : Sp g) : spR ℂ (γ' * γ) = spR ℂ γ' * spR ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma mul_mul_fromRows (γ' γ : Sp g) (τ : Pt g) (hN : (den γ.1 τ).det ≠ 0) :
    spR ℂ (γ' * γ) * fromRows τ (1 : Pt g) =
      fromRows (numerator γ'.1 (act γ.1 τ) * den γ.1 τ) (den γ'.1 (act γ.1 τ) * den γ.1 τ) := by
  rw [spR_mul, Matrix.mul_assoc, map_mul_fromRows_act γ τ hN, ← Matrix.mul_assoc,
    map_mul_fromRows, fromRows_mul]

private lemma matrixAnalyticOnNhd_sym (s : Set (SymmetricCoordinateSpace g)) : MatrixAnalyticOnNhd ℂ (fun w : SymmetricCoordinateSpace g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : UpperTriangleIndex g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : UpperTriangleIndex g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma matrixAnalyticOnNhd_mul_sym_add (hU : U1) (M K : Pt g) (s : Set (SymmetricCoordinateSpace g)) :
    MatrixAnalyticOnNhd ℂ (fun w : SymmetricCoordinateSpace g => M * sym w + K) s := by
  have hM : MatrixAnalyticOnNhd ℂ (fun _ : SymmetricCoordinateSpace g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (SymmetricCoordinateSpace g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (matrixAnalyticOnNhd_sym s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma analyticAt_actV (hU : U1) (γ : Sp g) (v : SymmetricCoordinateSpace g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (actV γ) v := by
  have hX := matrixAnalyticOnNhd_mul_sym_add hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := matrixAnalyticOnNhd_mul_sym_add hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (SymmetricCoordinateSpace g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (SymmetricCoordinateSpace g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem symplecticActionOfMatrixCalculus_holds : SymplecticActionOfMatrixCalculus := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : act (1 : Sp g).1 (sym v) = sym v := by
      have e : ((1 : Sp g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [act, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [actV, h1, upperTriangleCoords_sym]
  have hsym : sym (actV γ v) = act γ.1 (sym v) :=
    sym_upperTriangleCoords _ (act_isSymm γ _ (sym_isSymm v) hN)
  refine ⟨analyticAt_actV hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact map_mul_fromRows_act γ (sym v) hN
  · have e := mul_mul_fromRows γ' γ (sym v) hN
    rw [map_mul_fromRows] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show upperTriangleCoords _ = upperTriangleCoords (act γ'.1 (sym (actV γ v)))
    rw [hsym]
    congr 1
    change numerator (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      numerator γ'.1 (act γ.1 (sym v)) * (den γ'.1 (act γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end SiegelZilberPink.AxSchanuelOnArc
