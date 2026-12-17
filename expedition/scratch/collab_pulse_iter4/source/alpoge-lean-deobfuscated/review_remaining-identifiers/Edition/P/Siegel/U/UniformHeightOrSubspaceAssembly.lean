/- Reading edition
Assembles the uniform height-or-subspace bounds from imported hypotheses, together with
explicit integer and exponential growth lemmas such as A·m+B ≤ 2^m and polynomial terms
dominated by E^c.
-/

import P.AdditionalResults.C.CardinalityBoundsForPairs
import P.Siegel.L.LieCoreAndCongruenceStatements
import P.Siegel.S.SiegelComparisonAndSliceStatements
import P.Siegel.T.TaggedOrbitLieAndSparsityStatements
import P.Siegel.S.SiegelCoverEffectiveOrbitStatement
import P.Siegel.C.CubicFactorIdentityProof
import P.Siegel.C.CayleyMatrixBoundedOperators
import P.Siegel.P.PigeonholeMatrixRepetition
import P.Siegel.S.SpectralProjectionVanishing
import P.Siegel.E.ExponentialDominanceBounds
import P.Siegel.C.ConjugatedRepresentationsAndSmallQuotients
import P.Siegel.M.MonotonicityAndModulusCombination
set_option autoImplicit false
noncomputable section
section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def CubicShiftFactorization : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    cubicShiftProduct a = cubicShiftProduct a * (r₀ • 1 + r₁ • b) * cubicShiftProduct b
open Polynomial in
theorem cubic_shift_factorization_holds : CubicShiftFactorization := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have e3 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have hEvalSecond := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at e3
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at hEvalSecond
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 hEvalSecond
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 e3 hEvalSecond
  rw [hq] at e2 e3
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) e3
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 hEvalSecond
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : cubicShiftProduct a * u = 0 := by rw [cubicShiftProduct, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => cubicShiftProduct a * z) hEvalSecond
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (cubicShiftProduct a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
end

section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem bound_of_inputs2 : coefficientNorm2 → SiegelQuadraticNormComparisons → StabilizerFixesCentralizerModLevel → CubicShiftFactorization → HolomorphicCommutatorKernelLift := by
  intro l1 gram_bound_holds _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := gram_bound_holds g R₀ hR hg₀
  set m : ℝ := (Fintype.card (SymplecticIndex g × SymplecticIndex g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.exists_pow_bound_const_mul ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hg₀)
    have b1 := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 1) b₀)
    have b2 := fun j => GrowthBounds.AbsLe.of_nat2 (j := j) (R := GrowthBounds.E 1 R₀) (b₁)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.AbsLe.of_nat2 (j := j) (R := GrowthBounds.E 1 R₀) (b₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun y => ⟨fun w => cubicShiftProduct (DomainSizeBound (cayleyBlock (sym w)) (cayleyBlock (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : EntrywiseDifferentiable fun _ : Point3 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.commutator_cayley_sub_smul (4 * I)).commutator_cayley_sub_smul (2 * I)
    exact fun p q => (holomorphic_scalar_cayley.mul h1 p q).sub (h1.mul holomorphic_scalar_cayley p q)
  change (DomainSizeBound (hcLe2 (sym w)) (hcLe2 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Control B (hcLe2 (sym w)) →
    _ ∧ (_ → Control _ ((DomainSizeBound (hcLe2 (sym w)) (hcLe2 (sym w)) ^ 2) y))
  have hτ : sym w ∈ siegelProof g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (hcLe2 τ) * toC (hcLe2 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := adjointSquare_commutator (cayleyBlock τ) (toC (hcLe2 τ))
  rw [cayleyMatrix_commutator_hodge l1 hτ, adjointSquare_smul, pairAd_sub] at hb
  have hr := adjointSquare_complexify (hcLe2 τ)
  have hBranchDecodable : ∀ B, Control B (hcLe2 τ) → IsCheapDecodable (4 * m * B) (DomainSizeBound (toC (hcLe2 τ)) (toC (hcLe2 τ))) := fun B h => isBoundedEnd_adjointSquare (entryBound_ofReal_iff.2 h)
  have hqGe2 := pairAd_annihilating_poly _ hsq
  have hqLe7 := pairAd_annihilating_poly _ (cayleyMatrix_mul_self τ)
  have hTauDecodable : ∀ B, Control B (cayleyBlock τ) → IsCheapDecodable (4 * m * B) (DomainSizeBound (cayleyBlock τ) (cayleyBlock τ)) := fun B h => isBoundedEnd_adjointSquare h
  generalize DomainSizeBound (toC (hcLe2 τ)) (toC (hcLe2 τ)) = D at *
  generalize DomainSizeBound (cayleyBlock τ) (cayleyBlock τ) = E at *
  generalize DomainSizeBound (hcLe2 τ) (hcLe2 τ) = D₀ at *
  have k1_2 := ops _ E D hqGe2 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have k2 := ops _ D E hqLe7 (by rw [← hb]; noncomm_ring)
  have hLower8 : cubicShiftProduct D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [cubicShiftProduct, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hIndexJ => ?_⟩
  · have z : (0 : TensorMatrix g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [k1_2, Module.End.mul_apply, hLower8, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hOneLeSq3 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hTauBound := (hE τ hτ).2.1 B (by linarith) hIndexJ
  have hLinearApproach : Control (2 * (C * B ^ 2)) (cayleyBlock τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : CoordinateFamily g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (isLinearApproach_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hTauBound i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hEDecodable : IsCheapDecodable K E := hTauDecodable _ hLinearApproach
  have hDDecodable : IsCheapDecodable K D := hBranchDecodable _ (bound_mono8 hIndexJ (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have hCubeNonneg : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((isBoundedEnd_cubicShiftProduct hEDecodable).mono (le_trans ?_ hK1)) μ _ (entryBound_ofReal_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right hCubeNonneg (by nlinarith)
  · have hProductBound := ((isBoundedEnd_cubicShiftProduct hDDecodable).mul ((isBoundedEnd_one.smul r₀).add (hEDecodable.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hCubeNonneg) hK1)
    have h1 := hProductBound μ _ hF p q
    rw [← Module.End.mul_apply, ← k2, hLower8] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
end

section
set_option linter.deprecated false
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace.G
theorem exists_linear_le_two_pow2 (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem bound_of_perturbation_and_blocks : SpecialLieStructure → BlockLieProducts → AnalyticDiscDistortion → heightComparison3 → CellProjectionCommutatorBounds → ManySpecialPointsBoundedVector := by
  intro hOverflow hBlock5 hStepBound gram_bound_holds hCapStep g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨C0, -, hE⟩ := gram_bound_holds g
  obtain ⟨C, b₀, hC, hT⟩ := hCapStep g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := GrowthBounds.exists_pow_bound_const_mul (16 * C) 4
  set n := Fintype.card (SymplecticIndex g × SymplecticIndex g) * Fintype.card (SymplecticIndex g × SymplecticIndex g) with hn
  obtain ⟨m, e₀, hm⟩ := exists_linear_le_two_pow2 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have hDAddSixLePow : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := GrowthBounds.exists_pow_bound_const_mul p 1
  obtain ⟨constE2, e₃, h3⟩ := GrowthBounds.exists_pow_bound_const_mul ((D + 6) ^ c₀) c₀
  refine ⟨c2 + constE2, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 2 hg₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 2 hC0Le)
    have b2 := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 2) b₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ hPos49 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hFirstCostLeSize, hFirstSizeLe⟩ := hG.base
  have hY := hG.two
  have hR := b1.1
  have hOneLeZ : 1 ≤ Z := by linarith
  set E := Real.exp Z with hOneLeExp2
  have hZAddOneLeE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hOneLeE : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 hPos49
  have hOneLeExpY2 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hIndexJ
  have hqGe2 : 18 * E ≤ q := Nat.le_ceil _
  have hEPowLeJ : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hJPos : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hQJPos : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 hJPos
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have hqLe7 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have hLambdaBounds : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hOneLeE
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hQJPos, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul hqLe7 hLambdaBounds (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul first_index_card_le_two_pow_T hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hQJPos, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [b2, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : TensorMatrix g ℤ, j < J → Control (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, IsSubalgebraAdmissible 𝔥 (τ false) ∧ IsCellProjection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + constE2) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.exists_scheme_bound_of_orthogonality j (q * J) (mul_pos q0 hJPos)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((hBlock5 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, hWitness⟩ := ((hOverflow g 𝔥 _ hN).2.2.2.1 N).1 a2
    have hEqZero3 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := hStepBound g a b1 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, b2, ← hFirstSizeLe] at e1
    have e2 := ((hE _ (hG.weightedColumnBlocks.mem _ hFirstCostLeSize false)).2.2.2 _ a1.1.1).2
    have e3 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨bound_mono8 ((hT 𝔥 _ N v hN hWitness).2.2.1 _ (by linarith) e3) ?_, τ, hτ1, hτ2, 𝔥, N, a1, hWitness, ?_⟩⟩
    · have hNLe25 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := hEqZero3.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (hDAddSixLePow.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) hNLe25 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at hEqZero3
      exact (hEqZero3.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ hOneLeZ (by omega))
  choose v hWitness using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : TensorMatrix g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    pigeonhole_repeated_matrix J v (E ^ p) E (one_le_pow₀ hOneLeE) (by linarith) (fun j hj => (hWitness j hj).1) (by
    refine le_trans ?_ hEPowLeJ
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨index, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 hJPos).ne')).1 h
  · refine bound_mono8 ((p2 index hj0).2 ▸ (hWitness index (p2 index hj0).1).1) ?_
    rw [hOneLeExp2, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (hWitness j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem chain_bound_of_inputs : coefficientNorm2 → GramDeterminantBounds → IntegerLatticeCramerBounds → StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators → GradedFamilyClosureStable → SmallOrbitCommutatorVanishes := by
  intro l1 routing_lower_bound gram _ height_bound_of_growth_and_placement hGrowth g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := height_bound_of_growth_and_placement g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) (GrowthBounds.E 1 R₀) (hR.E 1) (GrowthBounds.le_E_one_of_Le hR (GrowthBounds.Le.card_prod_prod_le (GrowthBounds.Le.pairSub hg₀)))
  rw [GrowthBounds.E_comp] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (SymplecticIndex g × SymplecticIndex g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := GrowthBounds.exists_pow_bound_const_mul (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 2 hg₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₁)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB hActionCond hWitness τ hτ hIndexJ h0 hη hw
  obtain ⟨hBounded, n, w, hn, hWordRep, hli, hFamilySpec⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hWitness fun a ha => by
    have h := hActionCond a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → TensorMatrix g ℤ := fun γ => adjointKron (ρ false γ) * v * adjointKron (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, kroneckerConj_one, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, adjointKron (ρ false γ) * z * adjointKron (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, kroneckerConj_mul, mul_assoc]⟩
  have hW : realSpan3 (Set.range y) = Submodule.span ℝ (Set.range fun i => toReal2 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := hFamilySpec γ (hA' γ)
      rwa [realSpan3, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (DomainSizeBound (hcLe2 (τ false)) (hcLe2 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (realSpan3 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((hGrowth g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (realSpan3 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [pairAd_sub, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have hOneLeSq3 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have hIndepBound := coeff_bound_of_integer_basis ((hg _ hOneLeSq3).1 n) (fun i => y (w i)) (fun i => bound_mono8 (hBounded _ _ (hWordRep i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at hIndepBound
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => spectralProjection_idempotent _ (pairAd_annihilating_poly _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, Control ε (spectralProjection2 (DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false))) (toReal2 (y (w i))))) →
      ∀ i, spectralProjection2 (DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false))) (toReal2 (y (w i))) = 0 := by
    intro τ' hτ'
    refine projection_eq_zero_of_small _ _ (hq τ' hτ').1 (fun i => ?_) K ε hIndepBound ?_
    · rw [← hW, spectralProjection_apply]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have hTauEstimate := hz τ hτ fun i p q => by
    obtain ⟨L, hLettersMem, hL2, hWordProd⟩ := hWordRep i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact hLettersMem.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← hWordProd, List.prod_inv_reverse]⟩
    rw [map_inv, (siegel_action_mem_and_equivariant routing_lower_bound _ (F.mem τ hτ false)).2] at h1
    have hEtaNonneg : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, b1, b2⟩ := hBounded _ _ (hWordRep i)
    refine le_trans (spectralProjection_conj_bound _ _ v hm hB hIndexJ (bound_mono8 b1 hBe) (bound_mono8 b2 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hEtaNonneg).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → CoordinateFamily g => hcLe2 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have hChain14 := eq_zero_on_preconnected_of_small F.conn (fun τ' i => spectralProjection2 (DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false))) (toReal2 (y (w i))))
    (fun i => (continuous_spectralProjection_apply (toReal2 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ hTauEstimate
  intro τ' hτ'
  have h2 : spectralProjection2 (DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false))) (toReal2 v) = 0 := by
    have h3 : toReal2 v ∈ realSpan3 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (hChain14 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
end

section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exists_pow_exp_dominates (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have hWNonneg : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.exists_pow_bound_const_mul (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have hOneLeZ3 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ hOneLeZ3 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ hOneLeZ3 (Nat.succ_ne_zero _)
  have h6 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (h6.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem final_implication : AnalyticUniformization.hLambdaBounds → LocalUniformization → BlockLieProducts → SiegelQuadraticNormComparisons → BoundedFrobeniusPrime → CellProjectionEstimates → ChainPropagationBound → HolomorphicCommutatorKernelLift → ManySpecialPointsBoundedVector → SmallOrbitCommutatorVanishes → CommonBoundedLieSubalgebra := by
  intro hSum8 hRoutingCost hBlock5 gram_bound_holds ch hEstimate13 prop hAuxProp hAuxBound hAuxStep g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨C, b₀, hC, hE⟩ := gram_bound_holds g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := hEstimate13 g
  obtain ⟨cF, b₃, hF⟩ := hAuxProp g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := hAuxBound g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨c₂, b₂, h₂⟩ := hAuxStep g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exists_pow_exp_dominates ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 3) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 3) b₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 3) b₃)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 3) b₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨hPos49, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, hWitness, hChain14⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb hPos49
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, hTauSpec, 𝔥, N, hNSpec, hpr, hN⟩ := hChain14 t₁ ht₁
  have F := D.weightedColumnBlocks
  obtain ⟨baseElem, hc0, -, hTauZeroMem, h0⟩ := D.base
  rw [← hc0] at h0
  have hBaseMem := F.mem τ₀ hTauZeroMem false
  have hS := F.mem τ hτ false
  have hImplies : ∀ (t : CoordinateFamily g) (𝔩 : Lie g), IsSubalgebraAdmissible 𝔩 t → TorsionMatrixCompatibility 𝔩 t := fun t 𝔩 h => ((hBlock5 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, hNSpec, ⟨hpr.1, fun X => ⟨map_mem2 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have hKLe : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have hPowLeExp : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_le_exp k').trans (Real.exp_le_exp.2 hKLe)
  have hOneLePow : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have hPowNonneg : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have hTwoLeU : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have hOneLeSq3 : 2 ≤ B := hTwoLeU.trans (le_exp_self U)
  have hOneLeExpY : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have b1 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact le_exp_self C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have b2 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact le_exp_self 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have first_index_card_le_two_pow_T : Control B v := bound_mono8 hWitness (Real.exp_le_exp.2 (by nlinarith))
  have hIndexJ : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ siegelProof g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → Control B (hcLe2 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine bound_mono8 ((((hE _ hBaseMem).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ b2)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 hPowLeExp (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, hFSpec⟩ := hF (toReal2 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen hOneLeSq3 (fun γ hγ => by
      have h := (((hE _ hBaseMem).2.2.2 _ (F.mem _ (F.diagonal_equalizer_stable γ τ₀ hTauZeroMem) false)).2 _ hOneLeExpY (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨bound_mono8 h.1 b1, bound_mono8 h.2 b1⟩) first_index_card_le_two_pow_T τ hτ
    (hIndexJ 0 (Nat.zero_le _) _ hS (by
      rw [hTauSpec]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ baseElem (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (hImplies _ _ hNSpec) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a baseElem).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : act2 (ρ false γ).1 (τ false) ∈ siegelProof g := F.mem _ (F.diagonal_equalizer_stable γ τ hτ) false
      have hw : sym (act5 (ρ false γ) (a.β t₁)) = act2 (ρ false γ).1 (τ false) := by
        rw [act5, ← hTauSpec, (hSum8 g).1 _ hS']
      have hw' : act5 (ρ false γ) (a.β t₁) ∈ heightSubmodule g := by
        change sym _ ∈ siegelProof g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P baseElem (hΦ p q) hst
        (fun w hw he => ((hFSpec w hw).2 B B hOneLeSq3 (hIndexJ k' le_rfl _ hw he)).1 (entryBound_intCast_iff.2 first_index_card_le_two_pow_T) p q)
        (fun z hz => by
          obtain ⟨hOneLeZ2, t, ht, hTraceBound2, 𝔩, N', hDeg13, hNPos22, -⟩ := hChain14 z hz
          have h1 := (hT 𝔩 _ N' v (hImplies _ _ hDeg13) hNPos22).1
          have h2 := F.mem t ht false
          rw [hTraceBound2] at h1 h2
          exact ⟨hOneLeZ2, by rw [(hFSpec _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((hFSpec _ hw').2 B _ hOneLeSq3 (hIndexJ k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, hNSpec.1.2.1,
    ((hRoutingCost g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (hImplies _ _ hNSpec) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
end

section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem conjugated_dichotomy (height_bound_of_growth_and_placement : TwistedOrbitSpanGenerators) (gp : CongruenceDichotomy) (g c₁ c₂ R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ GrowthBounds.E 4 R₀)
    (b₂ : c₂ ≤ GrowthBounds.E 4 R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G)
    (y : TensorMatrix g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, CongruentMod 4 (σ γ).1 1) → (∀ γ, CongruentMod 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Control (Real.exp Y ^ c₁) y → TaggedSlotIndex σ A (Real.exp Y ^ c₁) → TaggedSlotIndex σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ levelPowerOperator → ∀ v v' : TensorMatrix g ℤ, ((∀ γ, placeDividesInt l (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ * v - v' * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹))) →
        l ∣ m) → IsSpanQuotient K c fun γ => placeDividesInt l (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ * v - v' * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.exists_pow_bound_const_mul (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₃)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₄)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 hm2 => ?_⟩
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twistMap2 σ σ' f f' y) (hB.trans (scale_le_level_bound hB _))
    fun k γ hw => bound_mono8 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * levelPowerOperator, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul hm2 neg_one_zpow_mul_self3 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (level7 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (has_small_quotient_mono (fun _ k => k) (by omega))
theorem explicit_elimination_assembly (en : SmallCoreStatement) (hNormSmul : CommonBoundedLieSubalgebra) (g c₀ R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hC0Le : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ),
    TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, IsSubalgebraAdmissible 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → Small2 (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, hNormSmul⟩ := hNormSmul g c₀ R₀ hR hg₀ hC0Le
  refine ⟨(c₂ + 2) * c₁, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 4) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, hPrime7, N, h1, h2, h3, h4⟩ := hNormSmul G ρ 𝒯 A a τ₀ Y D hb
  refine small_mono27 ?_ (en G ρ 𝒯 𝔥 hPrime7 N D.weightedColumnBlocks s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have h6 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem exists_pow_dominates_cubic_terms (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.exists_pow_bound_const_mul C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem gram_frame_assembly_main : GramDeterminantBounds → BlockLieProducts → SiegelQuadraticNormComparisons → StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators → CellProjectionEstimates → CongruenceDichotomy → UnipotentConjugatesCoreOrModulus → SmallCoreStatement → CommonBoundedLieSubalgebra → TranslationCompatibility → UnipotentCongruenceSparsity := fun routing_lower_bound hBlock5 gram_bound_holds _ height_bound_of_growth_and_placement hEstimate13 gp r2 en hNormSmul conjugation_invariance g c₀ R₀ hR hg₀ hC0Le => by
  obtain ⟨C, b₀, hC, gram_bound_holds⟩ := gram_bound_holds g R₀ hR hg₀
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  obtain ⟨c₁, e₁, sz⟩ := exists_pow_dominates_cubic_terms C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := conjugated_dichotomy height_bound_of_growth_and_placement gp g c₁ c₂ R₀ hR hg₀ (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 1) b₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)) b₂
  obtain ⟨c₄, b₄, joint_consequence_of_inputs⟩ := explicit_elimination_assembly en hNormSmul g c₀ R₀ hR hg₀ hC0Le
  refine ⟨2 * (c₃ + c₄), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 5) b₃)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 5) b₄)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 5) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 hTEq => ?_⟩
  have D' := (conjugation_invariance g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (conjugation_invariance g).2 α _ ha.1.1
  obtain ⟨hPrime7, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (hEstimate13 𝔥 _ N v ((hBlock5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α hPrime7 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  obtain ⟨hOneLeZ2, -, hDeg13, hNPos22⟩ := sz _ hE
  have m0 := D.weightedColumnBlocks.mem _ D.base.2.2.2.1 false
  have m1 := (siegel_action_mem_and_equivariant routing_lower_bound α m0).1
  have hb' := bound_mono8 hb le
  have rowSchedule : ∀ γ : SubFamily g, Eqv (Real.exp (Y + 1)) (act2 α.1 (τ₀ false)) (act2 γ.1 (act2 α.1 (τ₀ false))) → _ := fun γ h =>
    (((gram_bound_holds _ m1).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : TaggedSlotIndex (conjHom α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bound_mono8 (rowSchedule _ (D'.eq x hx false)).1 hDeg13, bound_mono8 (rowSchedule _ (D'.eq x hx false)).2 hDeg13⟩
  have e : ∀ γ, (conjHom α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, coe_mul_coe_inv2]; rfl
  have hExpBound : Control (Real.exp (Y + 1) ^ c₁) (adTensor ((conjHom α (ρ false) T).1 - 1)) := by
    refine bound_mono8 (adMatrix_entryBound_two_mul (isLinearApproach_sub (rowSchedule _ ?_).1 isLinearApproach_one)) hNPos22
    have k := (((gram_bound_holds _ m0).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ m0).1).2 _ (by linarith [two_le_exp_of_two_le hY]) hT).2.1 _ le
    have := (((gram_bound_holds _ m0).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← arithmeticAction_mul_apply routing_lower_bound _ _ m0, conjHom_apply, inv_mul_cancel_right, arithmeticAction_mul_apply routing_lower_bound _ _ m0]
  refine (r2 G _ _ A _ T hPrime7 N _ D'.weightedColumnBlocks D.gen (hE.trans hOneLeZ2) sh hExpBound (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((hBlock5 g _).2.1 hPrime7 ha'.1).1 hp' (hN.trans (le.trans hOneLeZ2))).imp
    (fun h => g1 _ (small_mono27 (up hY (by omega)) (joint_consequence_of_inputs G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ hPrime7 ha' h)))
    fun ⟨m, k1_2, k2, hLower8⟩ => ?_
  · simpa [conjHom_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * coe_inv_mul_coe2 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : SubFamily g, repMatrix ℤ γ = γ.1 := fun γ => by ext; simp [repMatrix]
    have := conjAct_infSymplectic α _ hTEq
    rwa [conjAction3, z, z] at this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := fin G _ _ A _ _ K m D.gen (D'.weightedColumnBlocks.four false) (D'.weightedColumnBlocks.four false) D'.two
      (hE.trans hOneLeZ2) hExpBound sh sh k1_2 k2
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (Real.exp_le_exp.2 ?_), fun l hl hd => has_small_quotient_mono (fun γ h => ?_) (by omega)
      (level7 l hl hd _ _ fun h => hLower8 l fun γ => by simpa only [adjoint_conj_commOp_eq_conj_element] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [adjoint_conj_commOp_eq_conj_element, e, ← kroneckerConj_conj_adMatrix]
      convert dvdEntries_mul_right (dvdEntries_mul_left (adjointKron α) h) (adjointKron α⁻¹) using 1
      generalize adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) adjointKron α * x * kroneckerConj_inv_mul α * v * adjointKron α⁻¹ - adjointKron α * v * kroneckerConj_inv_mul α * x * adjointKron α⁻¹
theorem graded_closure_frame_assembly : GramDeterminantBounds → BlockLieProducts → SiegelQuadraticNormComparisons → StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators → CellProjectionEstimates → CongruenceDichotomy → GradedFamilyClosureStable → TwistedCommutatorBound → SmallCoreStatement → CommonBoundedLieSubalgebra → TranslationCompatibility → TwistedCongruenceSparsity := fun routing_lower_bound hBlock5 gram_bound_holds _ height_bound_of_growth_and_placement hEstimate13 gp hGapBound r1 en hNormSmul conjugation_invariance g c₀ R₀ hR hg₀ hC0Le => by
  obtain ⟨C, b₀, hC, gram_bound_holds⟩ := gram_bound_holds g R₀ hR hg₀
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  obtain ⟨c₁, e₁, sz⟩ := exists_pow_dominates_cubic_terms C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := conjugated_dichotomy height_bound_of_growth_and_placement gp g c₁ c₂ R₀ hR hg₀ (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 1) b₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)) b₂
  obtain ⟨c₄, b₄, joint_consequence_of_inputs⟩ := explicit_elimination_assembly en hNormSmul g c₀ R₀ hR hg₀ hC0Le
  refine ⟨2 * (c₃ + c₄), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 5) b₃)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 5) b₄)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 5) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN hHyp cl q0 hqGe2 ne => ?_⟩
  let β : Bool → SubFamily g := fun j => cond j (α * κ⁻¹) α
  have D' := (conjugation_invariance g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (conjugation_invariance g).2 α _ ha.1.1
  obtain ⟨hPrime7, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (hEstimate13 𝔥 _ N v ((hBlock5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α hPrime7 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  have hOneLeExp2 : 1 ≤ Real.exp Y := by linarith [two_le_exp_of_two_le hY]
  obtain ⟨hOneLeZ2, hTraceBound2, hDeg13, -⟩ := sz _ hE
  have m0 := D.weightedColumnBlocks.mem _ D.base.2.2.2.1
  have m1 := D'.weightedColumnBlocks.mem _ D'.base.2.2.2.1
  have mb' := (siegel_action_mem_and_equivariant routing_lower_bound α hHyp).1
  have mk := (siegel_action_mem_and_equivariant routing_lower_bound κ hHyp).1
  have hActionCancel : act2 (α * κ⁻¹).1 (act2 κ.1 b) = act2 α.1 b := by rw [← arithmeticAction_mul_apply routing_lower_bound _ _ hHyp, inv_mul_cancel_right]
  have hb' := bound_mono8 hb le
  have b1 := (((gram_bound_holds _ (m1 false)).2.2.2 _ mb').2 _ hOneLeExp2 ((((gram_bound_holds _ (m0 false)).2.2.2 _ hHyp).2 _ hOneLeExp2 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have hqLe7 := (((gram_bound_holds _ (m0 true)).2.2.2 _ mk).2 _ hOneLeExp2 hqGe2).2.2.2.1 (α * κ⁻¹)
  rw [hActionCancel] at hqLe7
  have b2 := bound_mono8 ((((gram_bound_holds _ mb').2.2.2 _ (m1 true)).2 _ hOneLeExp2
    (((gram_bound_holds _ (m1 true)).2.2.2 _ mb').2 _ hOneLeExp2 hqLe7).1).2.2.2.2.1 _ b1)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have rowSchedule : ∀ j, ∀ x ∈ A, ∀ B, Control B (hcLe2 (modularAction β τ₀ j)) → _ := fun j x hx B h =>
    (((gram_bound_holds _ (m1 j)).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, TaggedSlotIndex (conjHom (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bound_mono8 (rowSchedule false x hx _ hb').1 hDeg13, bound_mono8 (rowSchedule false x hx _ hb').2 hDeg13⟩
    · exact ⟨bound_mono8 (rowSchedule true x hx _ b2).1 hTraceBound2, bound_mono8 (rowSchedule true x hx _ b2).2 hTraceBound2⟩
  have hConstMemClosure : (fun _ => act2 α.1 b) ∈ closure (modularAction β '' 𝒯) := by
    have co : ContinuousOn (modularAction β) {τ | ∀ j, τ j ∈ siegelProof g} := continuousOn_pi.2 fun j => by
      simp only [modularAction, (routing_lower_bound g).1]
      exact ((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (act2 κ.1 b) b) (by rintro (_ | _); exacts [hHyp, mk])).mono
      D.weightedColumnBlocks.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact hActionCancel.symm
  have hs' : modularAction β s ∈ modularAction β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ hPrime7 N _ ((hGapBound g).2 G _ _ D'.weightedColumnBlocks).1 D.gen (hE.trans hOneLeZ2) sh ⟨hConstMemClosure, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.weightedColumnBlocks.mem _ hs'⟩ ((hBlock5 g _).2.1 hPrime7 ha'.1).1 hp' (hN.trans (le.trans hOneLeZ2)) fun h => ne ?_).imp
    (fun h => g1 _ (small_mono27 (up hY (by omega)) (joint_consequence_of_inputs G _ _ A _ _ _ D' hb' _ hs' hPrime7 ha' h)))
    fun ⟨m, k1_2, k2, hLower8⟩ => ?_
  · have : act2 (κ * α⁻¹).1 (act2 (α * κ⁻¹).1 (s true)) = act2 (κ * α⁻¹).1 (act2 α.1 (s false)) := congrArg _ h
    rwa [← arithmeticAction_mul_apply routing_lower_bound _ _ (D.weightedColumnBlocks.mem s hs _), ← arithmeticAction_mul_apply routing_lower_bound _ _ (D.weightedColumnBlocks.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, arithmeticAction_one_apply routing_lower_bound] at this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := fin G _ _ A 1 _ K m D.gen (D'.weightedColumnBlocks.four true) (D'.weightedColumnBlocks.four false) D'.two
      (hE.trans hOneLeZ2) (bound_mono8 isLinearApproach_one (by linarith)) (sh true) (sh false) k1_2 k2
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => has_small_quotient_mono (fun γ h => ?_) (by omega)
      (level7 l hl hd _ (adjointKron (α * κ⁻¹) * v' * adjointKron (α * κ⁻¹)⁻¹) fun h => hLower8 l _ fun γ => by
        simpa only [mul_one, ← kroneckerConj_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : adjointKron (conjHom (β true) (ρ true) γ) * 1 * adjointKron (conjHom (β false) (ρ false) γ)⁻¹ =
          adjointKron (α * κ⁻¹) * adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) * adjointKron α⁻¹ := by
        simp only [mul_one, ← kroneckerConj_mul, conjHom_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert dvdEntries_mul_right (dvdEntries_mul_left (adjointKron (α * κ⁻¹)) h) (adjointKron α⁻¹) using 1
      generalize adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) adjointKron δ * x * kroneckerConj_inv_mul α * v * adjointKron α⁻¹ - adjointKron δ * v' * kroneckerConj_inv_mul δ * x * adjointKron α⁻¹
end Siegel2.uniformHeightOrSubspace.G
end

section
set_option linter.deprecated false
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}
theorem combined_bound_implication : AnalyticUniformization.hLambdaBounds → SiegelProductProjections → CoverReferencePointEquivalences → TwistedCongruenceSparsity → UnipotentCongruenceSparsity → EffectiveDomainAndChartBounds := by
  intro hSum8 _ wittData oneUnitWitt wittAux g c₀ d _ R₀ hR hg₀ hC0Le _
  obtain ⟨c1, b₁, h1⟩ := wittData g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨c2, b₂, h2⟩ := oneUnitWitt g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨constE2, b₃, h3⟩ := wittAux g c₀ R₀ hR hg₀ hC0Le
  refine ⟨(c1 + 2) * (c2 + constE2) + 2, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 6) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 6) b₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 6) b₃)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 6) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 hEqZero3 hNLe25 hIterAckFourLe a7 hAckSixIterLe hGroundDominates => ?_⟩
  obtain ⟨r, y, n, β, hBeta, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 hEqZero3 hNLe25 hIterAckFourLe a7 hAckSixIterLe hGroundDominates
  refine ⟨r, y, n, β, hBeta, T, hP, fun s hs 𝔥 N v K κ b1 b2 first_index_card_le_two_pow_T => ?_⟩
  by_cases hSmall32 : Small2 (sym (blockComponent3 false s.2.1)) (X ^ ((c1 + 2) * (c2 + constE2) + 2))
  · exact Or.inl hSmall32
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hOneLeXK : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + constE2, ¬ Small2 (sym (blockComponent3 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hSmall32 (small_mono26 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hOneLeXK (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hOneLeXK (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + constE2, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + constE2))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hOneLeXK) hc))
  have hN := first_index_card_le_two_pow_T.trans (Real.exp_le_exp.2 hXY)
  have hOneLeExp : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + constE2))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((combine_exceptional_moduli (B := (X + K) ^ ((c1 + 2) * (c2 + constE2))) _ _ (fun i => ?_) fun i => ?_).imp
    fun levelPowerOperator h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧ HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 (κ i) b)
    swap
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ h => absurd h hb⟩
    by_cases hNonzero : blockComponent3 true s.2.1 = act5 (κ i) (blockComponent3 false s.2.1)
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ _ h => absurd hNonzero h⟩
    obtain ⟨b, l1, routing_lower_bound⟩ := hb
    have hk := sym_action_eq_modular_action hSum8 (κ i) l1.1
    obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := (h2 Γ ρ (weightPairs S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (blockComponent3 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_sym.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_sym.tendsto _).comp routing_lower_bound.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.monoElt i).2 (t * I) (by simpa [upperHalf] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ routing_lower_bound)
      fun h => hNonzero (((hSum8 g).2.1 _).1.symm.trans (congrArg upperTriangularCoords h))).resolve_left (hno _ (by omega))
    exact ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (hB _ (by omega)), fun l hl hd _ _ v' => smallQuotient_mono (level7 l hl hd v') (by nlinarith)⟩
  · by_cases hNonzero : ρ false (T i) = 1
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ h => absurd hNonzero h⟩
    obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := (h3 Γ ρ (weightPairs S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN (hE i false).1
      hNonzero (hP.wittVariables i false).1 (hP.wittVariables i false).2).resolve_left (hno _ (by omega))
    exact ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (hB _ (by omega)), fun l hl hd _ => smallQuotient_mono (level7 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + constE2)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + constE2))) := by gcongr <;> linarith
      _ = _ := by ring
end Siegel2.uniformHeightOrSubspace
end
