/- Reading edition
Defines integral real matrices with closure properties, introduces bounded rational points
in the period domain, shows stability under group action, and parametrizes admissible sets
via a Lie algebra decomposition.
-/

import P.SpecialSubvarieties.L.LinearParameterSpaceForThetaPoints
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.MixedShimura.H.HypothesisBundlesAndAssembly

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveVarieties2
open Matrix Complex MvPolynomial Filter Topology
open Siegel2 MixedShimura2 Siegel2.ThetaAndLieBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsIntegerMatrix {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem IsIntegerMatrix.add (h : IsIntegerMatrix A) (h' : IsIntegerMatrix B) : IsIntegerMatrix (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem IsIntegerMatrix.smul (h : IsIntegerMatrix A) (k : ℤ) : IsIntegerMatrix ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem IsIntegerMatrix.mul [Fintype n] {C : Matrix n o ℝ} (h : IsIntegerMatrix A) (h' : IsIntegerMatrix C) : IsIntegerMatrix (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem IsIntegerMatrix.translateWitt (h : IsIntegerMatrix A) : IsIntegerMatrix Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem IsIntegerMatrix.sum2 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    IsIntegerMatrix (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem IsIntegerMatrix.scaledBoxBudget {a b : IsPowerProductForm g r ℝ} (h : IsIntegerMatrix a) (h' : IsIntegerMatrix b) : IsIntegerMatrix (scaledBoxBudget a b) := by
  have j : IsIntegerMatrix (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [MixedShimura2.scaledBoxBudget, sub_eq_add_neg] using ((h'.translateWitt.mul j).mul h).add (((h.translateWitt.mul j).mul h').smul (-1))
end

def IsBoundedRationalPoint (q Y : ℕ) (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ (∃ t : MatrixFamily g ℤ, IsInfinitesimallySymplectic t ∧ ThetaAndLieBounds.RationalSlTwoFrame ⊤ t (tau2 T) ∧
  |(t * t).trace| ≤ Y) ∧ IsIntegerMatrix ((q : ℝ) • lowerUnit T) ∧ ∃ s, hSignSq T = local_rules s ∧ IsIntegerMatrix ((q : ℝ) • s)

theorem ex_pow_eq_one_of_mul_eq_int {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem thetaFunction_eq (τ : CoordinateFamily g) : MixedShimura2.realOrder τ = ThetaAndLieBounds.realOrder τ := funext fun y => by unfold MixedShimura2.realOrder ThetaAndLieBounds.realOrder; rfl

variable (f : ThetaAndLieBounds.Frame)
include f

theorem IsBoundedRationalPoint.act2 (routing_lower_bound : JacobiGroupLiftStatement) (hLevelProps : MixedCoordinateStatement) {q Y : ℕ} {T : CoordinateFamily (g + r)} (h : IsBoundedRationalPoint q Y T) {γ : SubFamily (g + r)} (i : FixesLowVectors γ) :
    IsBoundedRationalPoint (2 * q) Y (act2 γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, hEstimate13⟩, hWitness, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (routing_lower_bound g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, hFinalCondition⟩ := action_on_grid_components f hLevelProps (symm_of_fixes_low routing_lower_bound i e) e hT
  have hCastMatrixMem : IsIntegerMatrix (realMatrix (b.map Int.cast)) := ⟨b, by ext; simp [realMatrix]⟩
  have hProductMem := (show IsIntegerMatrix (intMatrixToReal2 γ₀.1) from ⟨_, rfl⟩).mul hWitness
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, inf_symplectic_cast_real_iff.1 (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3]; exact isInfinitesimallySymplectic_conj γ₀ (inf_symplectic_cast_real_iff.2 t1)),
    a2 ▸ frame_conj_action_transport f.hL2 (γ := γ₀) (liePrime := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (realMatrix ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (intMatrixToReal2 γ₀.1 * lowerUnit T)),
    hFinalCondition.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, inv_mul2, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, inv_mul2, one_mul]
  · convert (hProductMem.add (hCastMatrixMem.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show IsIntegerMatrix _ from ⟨c, rfl⟩).smul q).add (hCastMatrixMem.scaledBoxBudget hProductMem)) using 1
    generalize realMatrix (b.map Int.cast) = y
    ext
    simp [realMatrix, scaledBoxBudget]
    ring

theorem IsBoundedRationalPoint.exists_integral_scaling_with_conjugate_bound (b1 : hBOne) {M q R : ℕ} (G : GrowthBounds.Good g (M * q) R) (H : GrowthBounds.heightOrSubspaceAlt g (M * q) R) {T : CoordinateFamily (g + r)}
    (h : IsBoundedRationalPoint q R T) : ∃ (k : ThetaAndLieBounds.ComplexSubfield) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ GrowthBounds.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * MixedShimura2.co M T i ∈ k ∧ IsIntegral ℤ (s * MixedShimura2.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * MixedShimura2.co M T i)‖ ≤ Real.exp (GrowthBounds.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, hEstimate13⟩, ⟨v, hWitness⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, hKCondition, hKBound, -, s, s0, hs⟩ := exists_field_degree_and_size_bound f G H hT.2 t1 t2 hEstimate13
  refine ⟨k, s, ⟨hKCondition.2.1, hKBound⟩, s0, fun i => ?_⟩
  have hM := G.grading_rep.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := ThetaAndLieBounds.preliminary_hypotheses.hTwoPowLe6 f.hOneLeL4 f.hSetup (ThetaAndLieBounds.preliminary_hypotheses.hD1 f.hOneLeL4)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, MixedShimura2.pairIndicator i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [MixedShimura2.pairIndicator]⟩
  obtain ⟨c, ζ, hZetaCondition, hShiftEq⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (lowerUnit T *ᵥ fun j => (MixedShimura2.pairIndicator i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * lowerUnit T a j := fun j => congrFun (congrFun hWitness a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : MixedShimura2.realOrder (tau2 T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * thetaConstantAtLevel (M * q) (tau2 T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans hShiftEq)
    rw [thetaFunction_eq]
    refine congrArg (ThetaAndLieBounds.realOrder (tau2 T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, hCoeffEq⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ MixedShimura2.co M T i = ξ * thetaConstantAtLevel (M * q) (tau2 T) c := by
    rw [(((b1 g r).1 T hT).2.2.2 M i).1, e1, eval2, MixedShimura2.lowerTail, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, hZetaCondition, ex_pow_eq_one_of_mul_eq_int (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      ex_pow_eq_one_of_mul_eq_int (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * hSignSq T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have hQuadraticFormEq : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (MixedShimura2.pairIndicator i.1 j : ℂ)) ⬝ᵥ hSignSq T *ᵥ fun j => (MixedShimura2.pairIndicator i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, hQuadraticFormEq]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have hCastMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have hCastQNeZero : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [hCoeffEq, mul_left_comm]
  refine ⟨mul_mem (ThetaAndLieBounds.root_mem_subfield hM hKCondition.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem admissible_set_parametrization (l : auxiliaryForms) {𝔩 liePrime : Lie (g + r)} {b : IsPowerProductForm g r ℚ} {c : ReducedFourVertexData r ℚ} (hc : c.IsSymm) (powAct : HasBoundedDuplicationModel (jacobiBlockMatrix 1 b c) liePrime 𝔩)
    (w : lowerRightBlock2 g r ∈ liePrime) {T₀} (h : MixedShimura2.IsAdmissibleExtension 𝔩 T₀) : (∀ S ∈ two_pow_mono liePrime, S.IsSymm) ∧ (∀ T, MixedShimura2.IsAdmissibleExtension 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (Siegel2.IsAdmissibleExtension (baseBlockLieSubalgebra liePrime) τ ∧ v ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound liePrime) ∧ s ∈ baseChangeSubmodule ℂ (two_pow_mono liePrime)) ∧
      T = point2 τ (v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v))) ∧ ∀ τ v s, s.IsSymm →
      Siegel2.IsAdmissibleExtension (baseBlockLieSubalgebra liePrime) τ ∧ v ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound liePrime) ∧ s ∈ baseChangeSubmodule ℂ (two_pow_mono liePrime) →
      MixedShimura2.IsAdmissibleExtension 𝔩 (point2 τ (v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v))) := by
  have hGeneratorMem : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) := (((l.hOptimalInput g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det hGeneratorMem.1
  have e : ∀ τ ∈ siegelProof g, ∀ v s, s.IsSymm → rationalSymplecticAction (jacobiBlockMatrix 1 b c) (point2 τ v s) =
      point2 τ (v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v)) := fun τ h v s hs => by
    rw [((l.hSymmetricInput g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : MatrixFamily g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize jacobiBlockMatrix 1 b c = α at *
  have pq' := (l.subvar g r α hGeneratorMem).1
  have k := fun T (h : MixedShimura2.IsAdmissibleExtension 𝔩 T) => (((l.subvar g r _ pq').2.2.2 𝔩 liePrime fun A => by
    rw [powAct, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨normalizerWitness, -, eq, -⟩ := (l.subvarSpec g r _ h.1).2.2.1 liePrime (k _ h).2.1 (liePrime.le_normalizer w)
  have hForallT := fun T (h : T ∈ siegelBlockMatrices g r) => ((l.subvarSpec g r T h).2.1 _ _ _ normalizerWitness).1
  simp only [← eq w] at hForallT
  refine ⟨normalizerWitness.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.hSymmetricInput g r).1 _ m
    refine ⟨_, _, _, a2, (hForallT _ m).1 (k T hT), ?_⟩
    rw [← e (tau2 (rationalSymplecticAction α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.hMFourth g r T hT.1).2.2.2 _ pq').2.2 α hGeneratorMem, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.hSymmetricInput g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.subvar g r α hGeneratorMem).2.2.2 _ _ powAct).2.2 _ m).2.1 ((hForallT _ m).2 (by rwa [a1, a2, a3]))

end ZilberPink3.ProjectiveVarieties2
