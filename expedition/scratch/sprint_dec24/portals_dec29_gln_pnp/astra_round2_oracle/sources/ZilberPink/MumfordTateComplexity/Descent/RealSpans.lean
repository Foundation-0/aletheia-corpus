import ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem toR_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub (A B : Mat g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem toR_add (A B : Mat g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem toR_smul (c : ℚ) (A : Mat g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem trace_toR₂ (A : Mat g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem toR_J : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toQ_sub (A B : Mat g ℤ) : toQ (A - B) = toQ A - toQ B := by ext; simp [toQ]
theorem toQ_add (A B : Mat g ℤ) : toQ (A + B) = toQ A + toQ B := by ext; simp [toQ]
theorem toQ_smul (c : ℤ) (A : Mat g ℤ) : toQ (c • A) = (c : ℚ) • toQ A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem toQ_trace (A : Mat g ℤ) : (toQ A).trace = (A.trace : ℤ) := by simp [toQ, trace]
theorem toQ_J : toQ (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem toQ_one : toQ (1 : Mat g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem toQ_inj {A B : Mat g ℤ} (h : toQ A = toQ B) : A = B := Matrix.ext fun i j => by
  simpa [toQ] using congrFun (congrFun h i) j
theorem toR_toQ_eq_intMatrixToReal (A : Mat g ℤ) : toR (toQ A) = intMatrixToReal A := by ext; simp [toR, toQ, intMatrixToReal]

theorem scale (A : Mat g ℚ) : ∃ (m : ℤ) (B : Mat g ℤ), (m : ℚ) ≠ 0 ∧ toQ B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [toQ] using hc (i, j)⟩

variable {𝔩 𝔩' : Lie g} {τ : Pt g} {Y Z : Mat g ℝ}

theorem rs_le_of_toR_mem {P : Submodule ℝ (Mat g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : rs 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem toR_mem_rs₃ {A} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem realSpan_mono₄ (h : 𝔩 ≤ 𝔩') : rs 𝔩 ≤ rs 𝔩' := rs_le_of_toR_mem fun _ hA => toR_mem_rs₃ (h hA)
theorem commutator_mem_realSpan (h : Nor 𝔩 τ) (hY : Y ∈ rs 𝔩) : cx τ * Y - Y * cx τ ∈ rs 𝔩 :=
  rs_le_of_toR_mem (P := (rs 𝔩).comap (LinearMap.mulLeft ℝ (cx τ) - LinearMap.mulRight ℝ (cx τ))) h.2.2 hY
theorem commute_of_mem_rs (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ rs 𝔩) : Z * Y = Y * Z :=
  rs_le_of_toR_mem (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_mul_eq_zero_of_mem_rs (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ rs 𝔩) : (Z * Y).trace = 0 :=
  rs_le_of_toR_mem (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem isSp_of_mem_realSpan₂ (h : InSymplecticLieAlgebra₂ 𝔩) (hY : Y ∈ rs 𝔩) : IsSymplecticLie Y :=
  rs_le_of_toR_mem (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [toR_add, toR_mul, toR_mul, toR_J] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem realSpan_inf₃ (h4 : L4) (𝔩 𝔩' : Lie g) : rs (𝔩 ⊓ 𝔩') = rs 𝔩 ⊓ rs 𝔩' := by
  have := (h4 g).1 {𝔩, 𝔩'}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_bracket_mul_eq_trace_mul_bracket {R : Type} [CommRing R] (a b c : Mat g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem J_mul_qf_eq_cx (τ : Pt g) : J (Fin g) ℝ * qf τ = cx τ := by simp [qf, ← mul_assoc, J_squared]

end SiegelZilberPink.MumfordTateComplexityBound.T
