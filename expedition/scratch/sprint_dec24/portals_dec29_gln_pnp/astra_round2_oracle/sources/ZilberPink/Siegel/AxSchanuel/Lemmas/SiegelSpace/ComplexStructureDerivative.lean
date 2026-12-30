import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private lemma sym_apply_eq_coord (i j : Fin g) : ∃ p : UpperTriangleIndex g, ∀ y : SymmetricCoordinateSpace g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def realRows (y : SymmetricCoordinateSpace g) : Matrix (NN g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def imagRows (y : SymmetricCoordinateSpace g) : Matrix (NN g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma fderiv_re_coord (p : UpperTriangleIndex g) (v u : SymmetricCoordinateSpace g) :
    fderiv ℝ (fun y : SymmetricCoordinateSpace g => (y p).re) v u = (u p).re := by
  have h : (fun y : SymmetricCoordinateSpace g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma fderiv_im_coord (p : UpperTriangleIndex g) (v u : SymmetricCoordinateSpace g) :
    fderiv ℝ (fun y : SymmetricCoordinateSpace g => (y p).im) v u = (u p).im := by
  have h : (fun y : SymmetricCoordinateSpace g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analyticOnNhd_re_coord (p : UpperTriangleIndex g) (s : Set (SymmetricCoordinateSpace g)) :
    AnalyticOnNhd ℝ (fun y : SymmetricCoordinateSpace g => (y p).re) s := by
  have h : (fun y : SymmetricCoordinateSpace g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analyticOnNhd_im_coord (p : UpperTriangleIndex g) (s : Set (SymmetricCoordinateSpace g)) :
    AnalyticOnNhd ℝ (fun y : SymmetricCoordinateSpace g => (y p).im) s := by
  have h : (fun y : SymmetricCoordinateSpace g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analytic_realRows (s : Set (SymmetricCoordinateSpace g)) : MatrixAnalyticOnNhd ℝ (realRows (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simpa [realRows, hp] using analyticOnNhd_re_coord p s
  · simpa [realRows] using analyticOnNhd_const

private lemma analytic_imagRows (s : Set (SymmetricCoordinateSpace g)) : MatrixAnalyticOnNhd ℝ (imagRows (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simpa [imagRows, hp] using analyticOnNhd_im_coord p s
  · simpa [imagRows] using analyticOnNhd_const

private lemma matrixDeriv_realRows (v u : SymmetricCoordinateSpace g) :
    entrywiseDirectionalDeriv ℝ realRows v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simp [entrywiseDirectionalDeriv, realRows, hp, fderiv_re_coord]
  · simp [entrywiseDirectionalDeriv, realRows]

private lemma matrixDeriv_imagRows (v u : SymmetricCoordinateSpace g) :
    entrywiseDirectionalDeriv ℝ imagRows v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simp [entrywiseDirectionalDeriv, imagRows, hp, fderiv_im_coord]
  · simp [entrywiseDirectionalDeriv, imagRows]

private lemma matrixDeriv_congr {m n : Type} {F G : SymmetricCoordinateSpace g → Matrix m n ℝ} {v : SymmetricCoordinateSpace g} (h : F =ᶠ[𝓝 v] G)
    (u : SymmetricCoordinateSpace g) : entrywiseDirectionalDeriv ℝ F v u = entrywiseDirectionalDeriv ℝ G v u := by
  ext i j
  simp only [entrywiseDirectionalDeriv, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma matrixDeriv_neg {m n : Type} (F : SymmetricCoordinateSpace g → Matrix m n ℝ) (v u : SymmetricCoordinateSpace g) :
    entrywiseDirectionalDeriv ℝ (fun y => -F y) v u = -entrywiseDirectionalDeriv ℝ F v u := by
  ext i j
  simp only [entrywiseDirectionalDeriv, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma matrixDeriv_const {m n : Type} (c : Matrix m n ℝ) (v u : SymmetricCoordinateSpace g) :
    entrywiseDirectionalDeriv ℝ (fun _ : SymmetricCoordinateSpace g => c) v u = 0 := by
  ext i j
  simp [entrywiseDirectionalDeriv]

private lemma map_re_rows (y : SymmetricCoordinateSpace g) : (fromRows (sym y) (1 : Pt g)).map re = realRows y := by
  ext i j
  rcases i with i | i <;> simp [realRows, one_apply, apply_ite]

private lemma map_im_rows (y : SymmetricCoordinateSpace g) : (fromRows (sym y) (1 : Pt g)).map im = imagRows y := by
  ext i j
  rcases i with i | i <;> simp [imagRows, one_apply, apply_ite]

private lemma map_re_ofReal_mul {m n : Type} [Fintype m] (J : Matrix (NN g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma map_im_ofReal_mul {m n : Type} [Fintype m] (J : Matrix (NN g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma mul_rows_of_isComplexStructure (y : SymmetricCoordinateSpace g) (J : Mat g ℝ) (h : IsComplexStructureOf (sym y) J) :
    J * realRows y = -imagRows y ∧ J * imagRows y = realRows y := by
  have hre := congrArg (fun M => M.map re) h
  have him := congrArg (fun M => M.map im) h
  simp only [map_re_ofReal_mul, map_im_ofReal_mul, map_re_rows, map_im_rows] at hre him
  constructor
  · rw [hre]; ext i j; simp [← map_im_rows]
  · rw [him]; ext i j; simp [← map_re_rows]

private lemma rows_re_I_smul (w : SymmetricCoordinateSpace g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simp [hp]
  · simp

private lemma rows_im_I_smul (w : SymmetricCoordinateSpace g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_apply_eq_coord i j
    simp [hp]
  · simp

theorem complexStructureDerivativeImplication_holds : ComplexStructureDerivativeImplication := by
  intro hU1 hJ1 hJ3 g v hv w
  obtain ⟨hopen, hJan, -⟩ := hJ3 g
  have hnhds : HS g ∈ 𝓝 v := hopen.mem_nhds hv
  have hprod := (hU1 ℝ (SymmetricCoordinateSpace g) (HS g)).1
  have hprodX : ∀ u, entrywiseDirectionalDeriv ℝ (fun y => SiegelComplexStructureOfCoords y * realRows y) v u =
      entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v u * realRows v + SiegelComplexStructureOfCoords v * entrywiseDirectionalDeriv ℝ realRows v u := fun u =>
    (hprod (NN g) (NN g) (Fin g) SiegelComplexStructureOfCoords realRows hJan (analytic_realRows _)).2 v hv u
  have hprodY : ∀ u, entrywiseDirectionalDeriv ℝ (fun y => SiegelComplexStructureOfCoords y * imagRows y) v u =
      entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v u * imagRows v + SiegelComplexStructureOfCoords v * entrywiseDirectionalDeriv ℝ imagRows v u := fun u =>
    (hprod (NN g) (NN g) (Fin g) SiegelComplexStructureOfCoords imagRows hJan (analytic_imagRows _)).2 v hv u
  have hprodJ : entrywiseDirectionalDeriv ℝ (fun y => SiegelComplexStructureOfCoords y * SiegelComplexStructureOfCoords y) v w = entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w * SiegelComplexStructureOfCoords v + SiegelComplexStructureOfCoords v * entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w :=
    (hprod (NN g) (NN g) (NN g) SiegelComplexStructureOfCoords SiegelComplexStructureOfCoords hJan hJan).2 v hv w
  have hevX : (fun y => SiegelComplexStructureOfCoords y * realRows y) =ᶠ[𝓝 v] fun y => -imagRows y :=
    Filter.mem_of_superset hnhds fun y hy => (mul_rows_of_isComplexStructure y (SiegelComplexStructureOfCoords y) (hJ1 g (sym y) hy).1).1
  have hevY : (fun y => SiegelComplexStructureOfCoords y * imagRows y) =ᶠ[𝓝 v] realRows :=
    Filter.mem_of_superset hnhds fun y hy => (mul_rows_of_isComplexStructure y (SiegelComplexStructureOfCoords y) (hJ1 g (sym y) hy).1).2
  have hevJ : (fun y => SiegelComplexStructureOfCoords y * SiegelComplexStructureOfCoords y) =ᶠ[𝓝 v] fun _ => (-1 : Mat g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have eqX : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v u * realRows v +
      SiegelComplexStructureOfCoords v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hprodX u
    rw [matrixDeriv_congr hevX, matrixDeriv_neg, matrixDeriv_imagRows, matrixDeriv_realRows] at h
    exact h
  have eqY : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v u * imagRows v +
      SiegelComplexStructureOfCoords v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hprodY u
    rw [matrixDeriv_congr hevY, matrixDeriv_imagRows, matrixDeriv_realRows] at h
    exact h
  have hJJ : SiegelComplexStructureOfCoords v * SiegelComplexStructureOfCoords v = -1 := (hJ1 g (sym v) hv).2.1.1
  have h1 := eqX w
  have h2 := eqY w
  have h3 := eqX (I • w)
  have h4 := eqY (I • w)
  rw [rows_re_I_smul, rows_im_I_smul] at h3 h4
  set J := SiegelComplexStructureOfCoords v
  set D := entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w
  set E := entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * realRows v = 0 := by
    calc (E + J * D) * realRows v = E * realRows v + J * (D * realRows v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, hJJ]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * imagRows v = 0 := by
    calc (E + J * D) * imagRows v = E * imagRows v + J * (D * imagRows v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, hJJ]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : Pt g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (map_re_ofReal_mul (E + J * D) (fromRows (sym v) (1 : Pt g))) i) j
      rw [map_re_rows, kX] at h
      simpa using h
    · have h := congrFun (congrFun (map_im_ofReal_mul (E + J * D) (fromRows (sym v) (1 : Pt g))) i) j
      rw [map_im_rows, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) hv).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← hprodJ, matrixDeriv_congr hevJ, matrixDeriv_const]
  simpa [pp, LinearMap.mem_ker] using hD

end SiegelZilberPink.AxSchanuelOnArc
