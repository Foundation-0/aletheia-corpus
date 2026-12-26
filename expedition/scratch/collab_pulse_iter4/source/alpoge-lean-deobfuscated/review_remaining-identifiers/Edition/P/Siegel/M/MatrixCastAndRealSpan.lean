/- Reading edition
Proves that integer to rational matrix casting respects ring operations, trace and J, and
that commutation, trace vanishing, and symplecticity pass from Lie algebra generators to
their real span.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem toR_mul7 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub3 (A B : MatrixFamily g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem toR_add2 (A B : MatrixFamily g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem toR_smul (c : ℚ) (A : MatrixFamily g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem trace_to_real2 (A : MatrixFamily g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem toR_J : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem rat_matrix_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intToRat_sub (A B : MatrixFamily g ℤ) : intToRat (A - B) = intToRat A - intToRat B := by ext; simp [intToRat]
theorem intToRat_add (A B : MatrixFamily g ℤ) : intToRat (A + B) = intToRat A + intToRat B := by ext; simp [intToRat]
theorem intToRat_smul (c : ℤ) (A : MatrixFamily g ℤ) : intToRat (c • A) = (c : ℚ) • intToRat A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem intToRat_trace (A : MatrixFamily g ℤ) : (intToRat A).trace = (A.trace : ℤ) := by simp [intToRat, trace]
theorem intToRat_J : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem rat_matrix_one : intToRat (1 : MatrixFamily g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem intToRat_injective {A B : MatrixFamily g ℤ} (h : intToRat A = intToRat B) : A = B := Matrix.ext fun i j => by
  simpa [intToRat] using congrFun (congrFun h i) j
theorem toR_intCast2 (A : MatrixFamily g ℤ) : toR (intToRat A) = intMatrixToReal2 A := by ext; simp [toR, intToRat, intMatrixToReal2]

theorem exists_int_multiple (A : MatrixFamily g ℚ) : ∃ (m : ℤ) (B : MatrixFamily g ℤ), (m : ℚ) ≠ 0 ∧ intToRat B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [intToRat] using hc (i, j)⟩

variable {𝔩 liePrime : Lie g} {τ : CoordinateFamily g} {Y Z : MatrixFamily g ℝ}

theorem realSpan_le_iff {P : Submodule ℝ (MatrixFamily g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : project2 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem mem_real_span_iff_rho_add_central {A} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem lie_image_span_mono (h : 𝔩 ≤ liePrime) : project2 𝔩 ≤ project2 liePrime := realSpan_le_iff fun _ hA => mem_real_span_iff_rho_add_central (h hA)
theorem commutator_mem5 (h : TorsionMatrixCompatibility 𝔩 τ) (hY : Y ∈ project2 𝔩) : hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 𝔩 :=
  realSpan_le_iff (P := (project2 𝔩).comap (LinearMap.mulLeft ℝ (hcLe2 τ) - LinearMap.mulRight ℝ (hcLe2 τ))) h.2.2 hY
theorem commute_of_mem_realSpan (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ project2 𝔩) : Z * Y = Y * Z :=
  realSpan_le_iff (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_mul_zero_of_mem_realSpan (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ project2 𝔩) : (Z * Y).trace = 0 :=
  realSpan_le_iff (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem symplectic_of_mem_realSpan (h : IsSymplecticLieSubalgebra 𝔩) (hY : Y ∈ project2 𝔩) : IsInfinitesimallySymplectic Y :=
  realSpan_le_iff (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [toR_add2, toR_mul7, toR_mul7, toR_J] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem realSpan_inf (h4 : LocalUniformization) (𝔩 liePrime : Lie g) : project2 (𝔩 ⊓ liePrime) = project2 𝔩 ⊓ project2 liePrime := by
  have := (h4 g).1 {𝔩, liePrime}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_commutator_mul2 {R : Type} [CommRing R] (a b c : MatrixFamily g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem J_mul_hodgeMetric (τ : CoordinateFamily g) : J (Fin g) ℝ * extendModuli τ = hcLe2 τ := by simp [extendModuli, ← mul_assoc, J_squared]

end Siegel2.ThetaAndLieBounds.T
