/- Reading edition
Defines a linear equivalence packing vectors indexed by pairs into matrices, proves how
Kronecker products with identity act through it, and derives reduction and tensor bound
statements.
-/

import P.Siegel.I.IntegralSymplecticMatrixLifting
import P.Siegel.B.BlockRestrictionAndSymplecticConjugation
import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds
import P.MixedShimura.M.MatrixCastsAndLowProjections
import P.MixedShimura.A.ArcReductionHypothesesAndStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Siegel2
open Siegel2.uniformHeightOrSubspace (Control)
open MixedShimura2.Special2.MainReduction3 (blockMatrixAction BoundedProjectorStatement CommutationCriterion)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_of_cast_mem_span cast_mul5 cast_injective4 cast_J)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem neg_trace_symplectic_product_pos (l1 : coefficientNorm2) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {z : MatrixFamily g ℝ} (h : z * hcLe2 τ = hcLe2 τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := Siegel2.uniformHeightOrSubspace.G.trace_mul_pos a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have hJSquared := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(hcLe2 τ * J (Fin g) ℝ)) (by
    unfold extendModuli; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - hJSquared), transpose_transpose,
    show zᵀ * extendModuli τ * z * -(hcLe2 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold extendModuli
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * hcLe2 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem arithmetic_reduction_statement_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hAtZero3 : ThetaMatrixArithmetic.hFirstFamily) : CommutationCriterion := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : MatrixFamily g ℤ →+* MatrixFamily g ℝ := (Int.castRingHom ℝ).mapMatrix
  have hToREqPhi : ∀ z, toR (intToRat z) = φ z := fun z => by ext i j; simp [toR, intToRat, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, CongruenceAndGaloisLifting.symplectic_val_mul_inv, map_one]
  let A : AddSubgroup (MatrixFamily g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * hcLe2 τ = hcLe2 τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(routing_lower_bound g).1, (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, hToREqPhi, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * hcLe2 τ * e1
      + e1 * (hcLe2 τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := CongruenceAndGaloisLifting.exists_clear_denominators11 x
  have key := hAtZero3 A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, CongruenceAndGaloisLifting.symplectic_inv_mul_val, mul_one] using this
    have a2 := congrArg intToRat a1
    rw [CongruenceAndGaloisLifting.rat_matrix_mul, CongruenceAndGaloisLifting.rat_matrix_mul, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := neg_trace_symplectic_product_pos l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← CongruenceAndGaloisLifting.mapMatrix_symplecticForm (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := CongruenceAndGaloisLifting.symplectic_val_mul_inv γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← hToREqPhi, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def matrixOfProdLinearEquiv (g r : ℕ) (R : Type) [CommRing R] : (SymplecticIndex g × Fin r → R) ≃ₗ[R] MixedShimura2.IsPowerProductForm g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem packEquiv_apply (x : SymplecticIndex g × Fin r → R) (p j) : matrixOfProdLinearEquiv g r R x p j = x (p, j) := rfl
theorem packEquiv_kronecker_mulVec (A : MatrixFamily g R) (x : SymplecticIndex g × Fin r → R) :
    matrixOfProdLinearEquiv g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * matrixOfProdLinearEquiv g r R x := by
  ext p j
  simp [packEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := SymplecticIndex g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem packEquiv_mulVec_blocks (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (x : SymplecticIndex g × Fin r → R) :
    blockMatrixAction (fun j k => of fun p q => P (p, j) (q, k)) (matrixOfProdLinearEquiv g r R x) = matrixOfProdLinearEquiv g r R (P *ᵥ x) := by
  ext p j
  simp [blockMatrixAction, packEquiv_apply, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := SymplecticIndex g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem neg_kronecker_one (A : MatrixFamily g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem kronecker_one_mul_kronecker_one (A B : MatrixFamily g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem kronecker_one_transpose (A : MatrixFamily g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem map_kronecker_one2 {R' : Type} [CommRing R'] (f : R →+* R') (A : MatrixFamily g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem tensor_bound_statement_holds (l1 : coefficientNorm2) (e1 : ThetaMatrixArithmetic.hKPow) : BoundedProjectorStatement := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (SymplecticIndex g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX hTau hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ hTau.1
  have hKroneckerJSquared : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [kronecker_one_mul_kronecker_one, J_squared, neg_kronecker_one, one_kronecker_one]
  have hCastKroneckerJ : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (map_kronecker_one2 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have hMatrixPairing : ∀ (A : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℝ) x y,
      ThetaMatrixArithmetic.logDeriv2 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [ThetaMatrixArithmetic.logDeriv2, hCastKroneckerJ, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have hTransposeKroneckerMulJ : (hcLe2 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = extendModuli τ ⊗ₖ 1 := by
    rw [kronecker_one_transpose, kronecker_one_mul_kronecker_one, eq_neg_of_add_eq_zero_left a2]; rfl
  have hKroneckerPosDef := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ project2 𝔥, ∀ y ∈ baseChangeSubmodule ℝ B, Y * y ∈ baseChangeSubmodule ℝ B := fun Y hY y hy =>
    Siegel2.IsKeyConsistent.map_mem_of_mem_span4 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : MatrixFamily g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact span_induction_cast ⟨⟨(cast2 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (cast_mul5 (K := ℝ) A b).subst (motive := (· ∈ baseChangeSubmodule ℝ B)) (rat_cast_mem_base_change (hB A hA b hb))) y hy)
  have hComapInvariant : ∀ Y ∈ project2 𝔥, ∀ x ∈ (baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap := fun Y hY x hx => by
    show matrixOfProdLinearEquiv g r ℝ _ ∈ baseChangeSubmodule ℝ B
    rw [packEquiv_kronecker_mulVec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, hPAction, -, hPSpec⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (hcLe2 τ ⊗ₖ 1) ((baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap) X
    ⟨by rw [kronecker_one_transpose, J_transpose, neg_kronecker_one], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, hKroneckerJSquared, neg_neg]),
      by rw [kronecker_one_mul_kronecker_one, a1, neg_kronecker_one, one_kronecker_one], fun x y => by
        rw [hMatrixPairing, hMatrixPairing, hTransposeKroneckerMulJ, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 hKroneckerPosDef.1).eq, dotProduct_comm],
      fun x hx => by rw [ThetaMatrixArithmetic.normSq2, hMatrixPairing, hTransposeKroneckerMulJ]; simpa using hKroneckerPosDef.dotProduct_mulVec_pos hx⟩
    ⟨hKroneckerJSquared ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => span_induction_cast (matrixOfProdLinearEquiv g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := CongruenceAndGaloisLifting.exists_denom_bound fun p : SymplecticIndex g × Fin r => b p.1 p.2
      have e : ThetaMatrixArithmetic.augmentedCoords z = (F : ℝ) • (matrixOfProdLinearEquiv g r ℝ).symm (cast2 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (rat_cast_mem_base_change (K := ℝ) hb)) _ hx) (hComapInvariant _ hTau.2.2)
  have cast : ∀ x : MixedShimura2.IsPowerProductForm g r ℚ, cast2 ℝ (blockMatrixAction (fun j k => of fun p q => P (p, j) (q, k)) x) =
      matrixOfProdLinearEquiv g r ℝ (ThetaMatrixArithmetic.realMatrix P *ᵥ (matrixOfProdLinearEquiv g r ℝ).symm (cast2 ℝ x)) := fun x => by
    rw [show x = matrixOfProdLinearEquiv g r ℚ ((matrixOfProdLinearEquiv g r ℚ).symm x) from rfl, packEquiv_mulVec_blocks]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_cast_mem_span (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => cast_injective4 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (rat_cast_mem_base_change (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (hPSpec _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (ThetaMatrixArithmetic.realMatrix P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← hMatrixPairing, hPAction, ThetaMatrixArithmetic.logDeriv2, hCastKroneckerJ, mulVec_mulVec, dotProduct_comm]
  have s2 : (cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * cast2 ℝ A ⊗ₖ 1) := by
    have := congrArg (cast2 ℝ) (eq_neg_of_add_eq_zero_left (hTau.2.1 A hA))
    rw [← neg_mul, cast_mul5, cast_mul5, ← J_transpose, cast2, cast2, cast2, transpose_map, transpose_map] at this
    rw [kronecker_one_transpose, kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, ← neg_kronecker_one, ← neg_mul, ← J_transpose, ← cast_J (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have hPFixesProduct : ThetaMatrixArithmetic.realMatrix P * (cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P) = cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (hComapInvariant _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have hTransposeEq := congrArg transpose hPFixesProduct
  have hRealJSquared := hKroneckerJSquared ℝ
  simp only [transpose_mul] at hTransposeEq
  have hCommuteP : cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P = ThetaMatrixArithmetic.realMatrix P * cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize ThetaMatrixArithmetic.realMatrix P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(hTransposeEq * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [hPFixesProduct] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + hRealJSquared * (a * p) - hRealJSquared * (p * a)
  refine cast_injective4 (K := ℝ) ?_
  rw [cast_mul5, cast_mul5]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := SymplecticIndex g), Matrix.one_apply, ThetaMatrixArithmetic.realMatrix, -Fintype.sum_sum_type] using
    congrFun (congrFun hCommuteP (p, j)) (q, k)

end MixedShimura2.Special2
