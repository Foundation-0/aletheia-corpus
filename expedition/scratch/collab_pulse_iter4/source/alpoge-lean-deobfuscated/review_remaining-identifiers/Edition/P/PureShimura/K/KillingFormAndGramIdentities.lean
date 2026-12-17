/- Reading edition
Collects matrix identities for adjoint maps and the Killing form, invariance under
automorphisms, Gram determinant rewriting, fixed vector vanishing, and a log-convexity
inequality for Gram determinants along involution orbits.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.T.TracePairingAlongGeodesics

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)

theorem complex_cast_mulVec {n : ℕ} (A : SquareMatrix n ℝ) (z : Vec2 n ℝ) : A.map ofReal *ᵥ permutationTags z = permutationTags (A *ᵥ z) := by
  ext i
  simp [permutationTags, Matrix.mulVec, dotProduct]

theorem complexAdjoint_eq_map_ad (D : Datum2) (y : Vec2 D.n ℝ) : D.complexAdjoint y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [Datum2.complexAdjoint, ad, permutationTags, Matrix.sum_apply]

theorem ad_zero6 (D : Datum2) : ad D.L ℝ (0 : Vec2 D.n ℝ) = 0 := by
  simp [ad]

theorem eq_zero_of_fixed_tangent (D : Datum2) (t : SquareMatrix D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (htFix : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : Vec2 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : Vec2 D.n ℝ) (hWitness : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [htFix] at this
  rw [Datum2.pp, LinearMap.mem_range] at hWitness
  obtain ⟨w, hw⟩ := hWitness
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have hMulVecV : D.complexAdjoint D.y₀ *ᵥ permutationTags v = permutationTags u := by rw [complexAdjoint_eq_map_ad, complex_cast_mulVec]
  have hMulVecU : D.complexAdjoint D.y₀ *ᵥ permutationTags u = -permutationTags v := by
    rw [complexAdjoint_eq_map_ad, complex_cast_mulVec, hAv]
    ext i
    simp [permutationTags]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : Vec2 D.n ℂ := (2 : ℂ)⁻¹ • (I • permutationTags u + permutationTags v) with hξ
  have hAdjXi : D.complexAdjoint D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • permutationTags v) + permutationTags u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hMulVecV, hMulVecU]
    simp
  have hAdjSq : D.complexAdjoint D.y₀ *ᵥ (D.complexAdjoint D.y₀ *ᵥ ξ) = -ξ := by
    rw [hAdjXi, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, hMulVecV, hMulVecU, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hPmFix : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [Datum2.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      hAdjSq, hAdjXi]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * permutationTags v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, complex_cast_mulVec, complex_cast_mulVec, htu, htv]
  have hz := h0 ξ hPmFix hT
  ext i
  have hi := congrFun hz i
  simp [hξ, permutationTags] at hi
  have hRe := congrArg Complex.re hi
  simpa using hRe

theorem quadForm_mulVec_eq_gram {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : SquareMatrix n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem local_chart_zero_dim (D : Datum2) (t P : SquareMatrix D.n ℝ) (hI : IsAdmissible14 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] Vec2 D.n ℂ) (χ : (Fin 0 → ℂ) → Vec2 D.n ℝ)
    (hch : LocalAlgebraicChart c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * killingMatrix2 D.L ℝ * B = 0) (hA : ∃ A : SquareMatrix j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : Vec2 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.pieceRange ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v hWitness htv =>
    eq_zero_of_fixed_tangent D t hI.1.1.2 hI.2.2.1 h0 v hWitness htv
  obtain ⟨A, hA⟩ := hA
  have hRangeW := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, quadForm_mulVec_eq_gram, hB]
      simp
    · intro v hWitness htv
      rw [hfix v hWitness htv, ad_zero6, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [hRangeW] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem local_chart_general_dim (D : Datum2) (t P : SquareMatrix D.n ℝ) (hI : IsAdmissible14 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] Vec2 D.n ℂ) (χ : (Fin d → ℂ) → Vec2 D.n ℝ)
    (hch : LocalAlgebraicChart c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * killingMatrix2 D.L ℝ * B = 0) (hA : ∃ A : SquareMatrix j ℝ, P * B = B * A) (hPBNe : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (local_chart_zero_dim D t P hI hW hP c β χ hch j B hB hA) hPBNe
  · exact hd


theorem bilinear_mulVec_eq_gram {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : SquareMatrix n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem trace_cast_mul (D : Datum2) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem killing_eq_trace_ad_mul2 (D : Datum2) (x y : Vec2 D.n ℝ) :
    x ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, trace_cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, killingMatrix2, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killing_invariant_of_aut (D : Datum2) (g : SquareMatrix D.n ℝ) (hg : N.isAutomorphismMatrix D g) : gᵀ * killingMatrix2 D.L ℝ * g = killingMatrix2 D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have hAdConj2 : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have hKillingInv : ∀ x y, x ⬝ᵥ ((gᵀ * killingMatrix2 D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ y) := by
    intro x y
    rw [← bilinear_mulVec_eq_gram, killing_eq_trace_ad_mul2, killing_eq_trace_ad_mul2, hAdConj2, hAdConj2]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := hKillingInv (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem form_invariant_of_aut (D : Datum2) (g : SquareMatrix D.n ℝ) (hg : N.isAutomorphismMatrix D g) (y : Vec2 D.n ℝ) :
    gᵀ * D.twistedKillingForm (g *ᵥ y) * g = D.twistedKillingForm y := by
  have hk := killing_invariant_of_aut D g hg
  have hAdConj2 : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [hAdConj2]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [hAdConj2]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [Datum2.twistedKillingForm, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem gram_det_log_convex (hG : AdmissibilityAlongDisc) (D : Datum2) (x : Vec2 D.n ℝ) (hx : x ∈ D.X) (hx' : N.exceptionRateNNReal D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    hRelation3 (D.twistedKillingForm D.y₀) B ^ 2 ≤ hRelation3 (D.twistedKillingForm x) B * hRelation3 (D.twistedKillingForm (N.exceptionRateNNReal D D.y₀ *ᵥ x)) B ∧
    (hRelation3 (D.twistedKillingForm x) B * hRelation3 (D.twistedKillingForm (N.exceptionRateNNReal D D.y₀ *ᵥ x)) B ≤ hRelation3 (D.twistedKillingForm D.y₀) B ^ 2 →
      ∃ A : SquareMatrix j ℝ, (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ periodPoints2 D.L := D.mem
  have hxp : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx
  have hComponentMem : N.exceptionRateNNReal D D.y₀ *ᵥ x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx'
  have hProdOne : (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x) * (L.twistMatrix D.L x * L.twistMatrix D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.twistMatrix D.L x) (L.twistMatrix D.L x), L.involution_mul_self hxp.1, one_mul, L.involution_mul_self hy.1]
  have hinv : (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x)⁻¹ = L.twistMatrix D.L x * L.twistMatrix D.L D.y₀ := Matrix.inv_eq_right_inv hProdOne
  have h1 : D.twistedKillingForm D.y₀ * (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x) = D.twistedKillingForm x := by
    have q := scaleFactor5.ContractibleTraceBalls.extend_mul_twist (L := D.L) (x := x) (y := D.y₀) hxp
    show L.extendModuli D.L D.y₀ * (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x) = L.extendModuli D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.twistMatrix D.L D.y₀) (L.twistMatrix D.L D.y₀), L.involution_mul_self hy.1, one_mul, L.involution_mul_self hxp.1, mul_one]
  have htx : L.twistMatrix D.L (L.twistMatrix D.L D.y₀ *ᵥ x) = L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x * L.twistMatrix D.L D.y₀ :=
    L.harm.twistMatrix (L.isAut_involution hy.1) (L.involution_mul_self hy.1)
  have h2 : D.twistedKillingForm D.y₀ * (L.twistMatrix D.L x * L.twistMatrix D.L D.y₀) = D.twistedKillingForm (N.exceptionRateNNReal D D.y₀ *ᵥ x) := by
    have q := scaleFactor5.ContractibleTraceBalls.extend_mul_twist (L := D.L) (x := N.exceptionRateNNReal D D.y₀ *ᵥ x) (y := D.y₀) hComponentMem
    show L.extendModuli D.L D.y₀ * (L.twistMatrix D.L x * L.twistMatrix D.L D.y₀) = L.extendModuli D.L (L.twistMatrix D.L D.y₀ *ᵥ x)
    have q' : L.extendModuli D.L (L.twistMatrix D.L D.y₀ *ᵥ x) * (L.twistMatrix D.L (L.twistMatrix D.L D.y₀ *ᵥ x) * L.twistMatrix D.L D.y₀) =
      L.extendModuli D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.twistMatrix D.L D.y₀) (L.twistMatrix D.L D.y₀), L.involution_mul_self hy.1, one_mul,
      ← mul_assoc (L.twistMatrix D.L x) (L.twistMatrix D.L x), L.involution_mul_self hxp.1, one_mul, L.involution_mul_self hy.1, mul_one]
  have hQ : (D.twistedKillingForm D.y₀).PosDef := hy.2
  have hPosDef : (D.twistedKillingForm D.y₀ * (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.twistedKillingForm D.y₀) (L.twistMatrix D.L D.y₀ * L.twistMatrix D.L x) B hQ hPosDef hB
  rw [hinv, h1, h2] at g
  exact g

end PureShimura2.SubdataAndModularForms
