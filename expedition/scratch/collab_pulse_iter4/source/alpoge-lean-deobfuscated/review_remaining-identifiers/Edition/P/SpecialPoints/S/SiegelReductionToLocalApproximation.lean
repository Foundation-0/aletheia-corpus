/- Reading edition
Derives a reduction constant for positive definite quadratic forms from fundamental domain
representatives, then converts it into an explicit local submodule approximation bound.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.PureShimura.S.SuccessiveMinimaReductionTheory
import P.PureShimura.B.BoundedGeneratorsViaLevelSeparation
import P.Siegel.S.SiegelThetaLevelConstants

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.W
open Matrix
open Siegel2.N (reduce2)

def CombinedMaskIndex (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), Siegel2.LaurentPoly c ((Siegel2.intMatrixToReal2 P.1)ᵀ * Q * Siegel2.intMatrixToReal2 P.1) χ
open Siegel2 PureShimura2.R in
theorem siegelReduction_of_domain (routing_lower_bound : GramDeterminantBounds) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ siegelProof n, ∃ γ : SubFamily n, IsReduced3 c (act2 γ.1 τ)) : CombinedMaskIndex c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := GaloisActionOnDomainPoints.posDef_quadratic_lower_bound hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have hScaledQ := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ siegelProof n :=
    ⟨((show (t • Q).IsSymm from hScaledQ.1).map _).smul _, im.symm ▸ hScaledQ⟩
  obtain ⟨γ, ⟨hGammaMem, hOrth⟩, r1, r2, hImageEq, -⟩ := H _ hτ
  have x := (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((act2 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := hOrth.1
  generalize act2 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show GaloisActionOnDomainPoints.realSquareMatrix (fromBlocks A B C D) = fromBlocks (intMatrixToReal2 A) (intMatrixToReal2 B) (intMatrixToReal2 C) (intMatrixToReal2 D) from fromBlocks_map _ _ _ _ _,
    hcLe2, hcLe2, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at hImageEq
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have hDetUnit := hOrth.det_pos.ne'.isUnit
  have s1 : intMatrixToReal2 B * (intMatrixToReal2 C)ᵀ + -(intMatrixToReal2 A * (intMatrixToReal2 D)ᵀ) = -1 := by
    have := congrArg GaloisActionOnDomainPoints.realSquareMatrix sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : intMatrixToReal2 D * (intMatrixToReal2 C)ᵀ + -(intMatrixToReal2 C * (intMatrixToReal2 D)ᵀ) = 0 := by
    have := congrArg GaloisActionOnDomainPoints.realSquareMatrix sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : intMatrixToReal2 D * (t • Q)⁻¹ * (intMatrixToReal2 D)ᵀ + intMatrixToReal2 C * (t • Q) * (intMatrixToReal2 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (intMatrixToReal2 D)ᵀ - x.2.2.2 * (intMatrixToReal2 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ intMatrixToReal2 C i j ^ 2 := by
      simpa [intMatrixToReal2] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => intMatrixToReal2 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (intMatrixToReal2 C i))
    have a3 : 0 ≤ (intMatrixToReal2 D * (t • Q)⁻¹ * (intMatrixToReal2 D)ᵀ) i i := (hScaledQ.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have hScaledDiagEq : (intMatrixToReal2 C * (t • Q) * (intMatrixToReal2 C)ᵀ) i i = t * (intMatrixToReal2 C i ⬝ᵥ Q *ᵥ intMatrixToReal2 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have hDiagEq := congrFun (congrFun S i) i
    have hInvColumnEstimate := hImageEq (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ hDetUnit, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at hInvColumnEstimate
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans hInvColumnEstimate
    rw [Matrix.add_apply, hScaledDiagEq] at hDiagEq
    have hInvDiagLower : t * l ≤ Y⁻¹ i i := by nlinarith
    have hScaledDiagBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left hInvDiagLower (mul_nonneg (sq_nonneg c) (this.le.trans hInvDiagLower))]
  have z : intMatrixToReal2 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have hDMulTransposeA : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have hMapDMulTransposeA : intMatrixToReal2 D * (intMatrixToReal2 A)ᵀ = 1 := (intCastMatrix_mul D Aᵀ).symm.trans (hDMulTransposeA ▸ map_one GaloisActionOnDomainPoints.realSquareMatrix)
  have y : intMatrixToReal2 A * Q * (intMatrixToReal2 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (intMatrixToReal2 A) hDetUnit]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ hScaledQ.det_pos.ne'.isUnit, mul_assoc, hMapDMulTransposeA, mul_one]
  have hInvTPos := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 hDMulTransposeA, hDMulTransposeA⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos hInvTPos (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hInvTPos, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) hInvTPos.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hImageEq m) hInvTPos.le
theorem finite_order_congruent_four_eq_id (gatherAt : Siegel2.N.SiegelReductionBound2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (n : ℕ) : CombinedMaskIndex (1 / reduce2 n) n := siegelReduction_of_domain routing_lower_bound
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold reduce2; positivity))) fun τ m => ((gatherAt n).1 τ m).imp fun _ => (gatherAt n).2 _
open PureShimura2 PureShimura2.SubdataAndModularForms in
theorem hSizeNonneg4 {n : ℕ} {c₀ : ℝ} (h : CombinedMaskIndex c₀ n) : TorusRealizesGoodSet.ReducedBasisWithStableMinima (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have hInvPos : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hOneLeA : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have hJDivLe : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have hJDivMulLe : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (hJDivLe j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have hPowLeC : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ hOneLeA hk
  have hc1 : 1 ≤ c := one_le_pow₀ hOneLeA
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ hInvPos.le hac j).trans (hPowLeC j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (hJDivLe j hj) j).trans (hPowLeC j (by omega))
  have hJDivPowLe : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (hJDivMulLe j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := hPowLeC _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using hPowLeC 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, hP0Spec, hWNeZero⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, hPSpec⟩ := exists_monotone_reduction Q P0 hP0Spec hWNeZero
  exact ⟨P, χ, hmono, reduced_of_le_const (inv_nonneg.2 (by linarith)) hci hPSpec,
    successive_minima_comparison hc₀ hc1 H1 H2 hJDivPowLe Q hQ P χ hmono hPSpec⟩
def countable_mvPolynomial2 (n : ℕ) : ℕ := ((n + 1) * (reduce2 n + 1)) ^ (2 * n + 1)
theorem successiveMinimum (hRelation3 : Siegel2.N.SiegelReductionBound2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (n : ℕ) : TorusRealizesGoodSet.ReducedBasisWithStableMinima (countable_mvPolynomial2 n) n := by
  have := hSizeNonneg4 (finite_order_congruent_four_eq_id hRelation3 routing_lower_bound n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end PureShimuraBounds2.W
namespace PureShimura2.BinaryField
open Matrix Module NumberField PureShimura2.L PureShimura2.E.Estimates31
open W (isIrreducibleDatum boundedIntegralGeneratorData)
theorem _root_.PureShimuraBounds2.W.exists_level_separating_family (n : ℕ) (D : Datum2) (X : ℕ) (hn : D.n ≤ n) (s : isIrreducibleDatum D) (hX : |(killingMatrix2 D.L ℤ).det| ≤ X) :
    PureShimuraBounds2.TorusRealizesGoodSet.ConsistentWithZero ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (adCentralizer D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (adCentralizer_mul_comm D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := exists_scalar_mul s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : boundedIntegralGeneratorData D = adCentralizer D.L ℚ := Set.ext fun _ => mem_centralizer_iff3.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* SquareMatrix D.n ℚ), ∀ ω, ω ∈ adCentralizer D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨adCentralizer D.L ℚ, f.toField, (adCentralizer D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ adCentralizer D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have hIntegral : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have hMapBasis : z (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (killingMatrix2 D.L ℤ).det ≠ 0 := fun q => killing_det_ne_zero (R := ℚ) D.mem (by rw [← hMapBasis, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((killingMatrix2 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (killingMatrix2 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := exists_integral_trace_representative ρ (hIntegral (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff3.1 (m x), mul_assoc, mem_centralizer_iff3.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff3.1 (m ξ), mul_assoc, ← ad_mulVec_of_mem (m ξ), ← killing_eq_trace_ad_mul, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(killingMatrix2 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (killingMatrix2 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have hNatAbsLe := Int.natAbs_le_of_dvd_ne_zero (discr_dvd_of_dual_integrality _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ hIntegral A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at hNatAbsLe
  obtain ⟨b, hb⟩ := PadicLevelBounds.HasBoundedProjectiveCoords.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (adCentralizer D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ adCentralizer D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (Transfer4.queryKey '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((killingMatrix2 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ adCentralizer D.L ℝ := r ▸ ratCastMatrix_mem_adCentralizer (m _)
  obtain ⟨P, P', d, u, q, w⟩ := exists_simultaneous_diagonalization4 (Q := D.twistedKillingForm y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * T := matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killingForm_centralizer_symm c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mem_centralizer_iff3.1 c y) 2).smul_right (2 : ℝ))
    rw [Datum2.twistedKillingForm, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [SubdataAndModularForms.hPolar, SubdataAndModularForms.hPolar, q, w, pow_mul]
  refine quadratic_bound u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := eigenvalue_eq_complex_embedding ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast nat_pow_bound rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) hNatAbsLe)
end PureShimura2.BinaryField
