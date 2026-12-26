/- Reading edition
Defines a determinant scaled integral adjoint, proves that it preserves equivariant
endomorphisms and establishes positivity of the associated trace pairing.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IntegralAdjoints
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scaledAdjoint (E a : Matrix ι ι ℤ) : Matrix ι ι ℤ := E.det • (E.adjugate * aᵀ * E)

section ring
variable {R : Type} [CommRing R]
theorem scaled_adjoint_commutes {E p q a : Matrix ι ι R} (hE : E * p = q * E) (ha : aᵀ * q = q * aᵀ) :
    E.det • (E.adjugate * aᵀ * E) * p = p * (E.det • (E.adjugate * aᵀ * E)) := by
  have k : E.det • (E.adjugate * q) = E.det • (p * E.adjugate) := by
    calc E.det • (E.adjugate * q) = E.adjugate * q * (E * E.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = E.adjugate * (q * E) * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = E.adjugate * (E * p) * E.adjugate := by rw [hE]
      _ = E.adjugate * E * p * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  calc E.det • (E.adjugate * aᵀ * E) * p = E.det • (E.adjugate * (aᵀ * q) * E) := by
        rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc, hE]
    _ = E.det • (E.adjugate * q) * aᵀ * E := by rw [ha]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = E.det • (p * E.adjugate) * aᵀ * E := by rw [k]
    _ = _ := by simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem cast_scaled_adjoint (E a : Matrix ι ι ℤ) :
    intMatrixCast4 R (scaledAdjoint E a) = (intMatrixCast4 R E).det • ((intMatrixCast4 R E).adjugate * (intMatrixCast4 R a)ᵀ * intMatrixCast4 R E) := by
  have e : intMatrixCast4 R E.adjugate = (intMatrixCast4 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (intMatrixCast4 R E).det := (Int.castRingHom R).map_det E
  have t : intMatrixCast4 R aᵀ = (intMatrixCast4 R a)ᵀ := by ext; simp
  have s : ∀ (c : ℤ) (X : Matrix ι ι ℤ), intMatrixCast4 R (c • X) = (c : R) • intMatrixCast4 R X := fun c X => by
    ext; simp only [intMatrixCast4, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [scaledAdjoint, s, int_matrix_cast_mul, int_matrix_cast_mul, t, e, d]

theorem cast_matrix_trace (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (intMatrixCast4 R a).trace :=
  AddMonoidHom.map_trace (Int.castRingHom R) a
end ring

def slotDegree {R : Type} [CommRing R] (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace

open scoped MatrixOrder in
theorem slot_degree_self_pos {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < slotDegree E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [slotDegree, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

variable {Γ : Type} [Group Γ]

theorem scaled_adjoint_mem_hom {L : LatticeRepresentationData Γ ι} {χ : Γ → ProfiniteIntegers} {E : Matrix ι ι ℤ} {Δ : Subgroup Γ} (hinv : IsPolarizationForm2 χ L E)
    {a : Matrix ι ι ℤ} (ha : a ∈ Hom L L Δ) : scaledAdjoint E a ∈ Hom L L Δ := by
  obtain ⟨-, ⟨hSkew, hQ⟩, hE⟩ := hinv
  refine ⟨?_, fun s hs => ?_⟩
  · have sym : (L.jᵀ * intMatrixCast4 ℝ E)ᵀ = L.jᵀ * intMatrixCast4 ℝ E := by
      have := hQ.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have sk : (intMatrixCast4 ℝ E)ᵀ = -intMatrixCast4 ℝ E := by
      rw [← domainActionMatrix_neg, ← hSkew]; ext; simp
    rw [transpose_mul, transpose_transpose, sk] at sym
    have hDomainJ : intMatrixCast4 ℝ E * L.j = -L.jᵀ * intMatrixCast4 ℝ E := by rw [Matrix.neg_mul, ← sym, Matrix.neg_mul, neg_neg]
    have hc : (intMatrixCast4 ℝ a)ᵀ * -L.jᵀ = -L.jᵀ * (intMatrixCast4 ℝ a)ᵀ := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← transpose_mul, ← transpose_mul, ha.1]
    rw [cast_scaled_adjoint]
    exact scaled_adjoint_commutes hDomainJ hc
  · have m1 : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have t : (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ = 1 := by rw [← transpose_mul, m1, transpose_one]
    have hDomainRho : intMatrixCast4 ProfiniteIntegers E * L.ρ s = (χ s • (L.ρ s⁻¹)ᵀ) * intMatrixCast4 ProfiniteIntegers E := by
      calc intMatrixCast4 ProfiniteIntegers E * L.ρ s = (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ * intMatrixCast4 ProfiniteIntegers E * L.ρ s := by rw [t, Matrix.one_mul]
        _ = (L.ρ s⁻¹)ᵀ * ((L.ρ s)ᵀ * intMatrixCast4 ProfiniteIntegers E * L.ρ s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE s, Matrix.mul_smul, Matrix.smul_mul]
    have hc : (intMatrixCast4 ProfiniteIntegers a)ᵀ * (χ s • (L.ρ s⁻¹)ᵀ) = (χ s • (L.ρ s⁻¹)ᵀ) * (intMatrixCast4 ProfiniteIntegers a)ᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← transpose_mul, ← transpose_mul, ha.2 _ (inv_mem hs)]
    rw [cast_scaled_adjoint]
    exact scaled_adjoint_commutes hDomainRho hc
end TorsionPoints2.P.IntegralAdjoints

open Matrix TorsionPoints2.P.IntegralAdjoints in
theorem TorsionPoints2.P.integral_adjoints_and_trace_nondegeneracy_of_base (hTorsionInput2 : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy := by
  intro Γ ι _ _ _ L χ E Δ hinv
  have hinv' := hinv
  obtain ⟨-, ⟨-, hQ⟩, -⟩ := hinv'
  have d : ((E.det : ℤ) : ℝ) = (intMatrixCast4 ℝ E).det := (Int.castRingHom ℝ).map_det E
  have hDetNeZero : (intMatrixCast4 ℝ E).det ≠ 0 := fun h => by
    have := hQ.det_pos
    rw [det_mul, h, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨fun a ha => ⟨E.det.natAbs ^ 2, scaledAdjoint E a, ?_, scaled_adjoint_mem_hom hinv ha, ?_⟩, fun y hy h0 => ?_⟩
  · have : E.det ≠ 0 := fun h => hDetNeZero (by rw [← d, h, Int.cast_zero])
    exact pow_pos (Int.natAbs_pos.2 this) 2
  · have hm : ((E.det.natAbs ^ 2 : ℕ) : ℝ) = (intMatrixCast4 ℝ E).det ^ 2 := by
      rw [← d]; first | simp [sq_abs] | (push_cast; simp [sq_abs])
    have hc : L.jᵀ * (intMatrixCast4 ℝ a)ᵀ = (intMatrixCast4 ℝ a)ᵀ * L.jᵀ := by rw [← transpose_mul, ← transpose_mul, ha.1]
    rw [cast_scaled_adjoint, ← Nat.cast_smul_eq_nsmul ℝ, hm]
    calc L.jᵀ * intMatrixCast4 ℝ E * ((intMatrixCast4 ℝ E).det • ((intMatrixCast4 ℝ E).adjugate * (intMatrixCast4 ℝ a)ᵀ * intMatrixCast4 ℝ E))
        = (intMatrixCast4 ℝ E).det • (L.jᵀ * (intMatrixCast4 ℝ E * (intMatrixCast4 ℝ E).adjugate) * (intMatrixCast4 ℝ a)ᵀ * intMatrixCast4 ℝ E) := by
          rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      _ = (intMatrixCast4 ℝ E).det ^ 2 • (L.jᵀ * (intMatrixCast4 ℝ a)ᵀ * intMatrixCast4 ℝ E) := by
          rw [mul_adjugate]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, sq]
      _ = _ := by rw [hc, Matrix.mul_assoc]
  · by_contra hNotZero3
    have hMatNeZero : intMatrixCast4 ℝ y ≠ 0 := fun e => hNotZero3 (by ext i k; simpa using congrFun (congrFun e i) k)
    have p := slot_degree_self_pos hQ hy.1 hMatNeZero
    have e : (((y * scaledAdjoint E y).trace : ℤ) : ℝ) = slotDegree (intMatrixCast4 ℝ E) (intMatrixCast4 ℝ y) (intMatrixCast4 ℝ y) := by
      rw [cast_matrix_trace, int_matrix_cast_mul, cast_scaled_adjoint]
      simp only [slotDegree, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h0 _ (scaled_adjoint_mem_hom hinv hy), Int.cast_zero] at e
    rw [← e] at p
    exact lt_irrefl _ p
