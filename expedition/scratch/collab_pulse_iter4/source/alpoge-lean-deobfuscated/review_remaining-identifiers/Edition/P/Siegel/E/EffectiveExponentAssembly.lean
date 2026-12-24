/- Reading edition
Assembles many effective exponent bounds, including discriminant logarithm estimates,
lattice kernel generators, polynomial degree bounds, and explicit exponents absorbing
polynomial expressions into powers of larger quantities.
-/

import P.AdditionalResults.P.PolynomialGrowthPredicate
import P.Siegel.E.ExplicitBoundVersionsOfModelHypotheses
import P.Siegel.P.PrimeAvoidanceAndDiscriminantBounds
import P.Siegel.M.ModelSpecializationTransferStatements
import P.Siegel.D.DiscriminantPrimeFactorBound
import P.Siegel.B.BoundedPolynomialDerivationSteps
import P.Siegel.P.PolynomialGrowthAndVandermondeBounds
import P.Siegel.B.BoundedFieldExtensionProof
import P.Siegel.M.ModelCoordinateIntegralityBounds
import P.Siegel.C.ComplexReindexingOfIntegerPolynomials
import P.Siegel.L.LevelFourChartsAndClosedFieldMaps
import P.Siegel.P.PolynomialExponentDomination
import P.Siegel.T.ThetaRatioIntegralityAndFieldBounds
import P.Siegel.G.GaloisActionOnThetaValues
set_option autoImplicit false
noncomputable section
section
namespace Siegel2.ValuationGaloisDescent
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration
theorem discr_log_bound_exponent : Siegel2.uniformHeightOrSubspace.LogDiscriminantPrimeSumBound := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => Siegel2.ValuationGaloisDescent.DiscriminantPrimeFactorBound.P.hKRate k⟩
theorem uniform_exponent_of_derivative_bounds (H : hErrorNonneg2) (hFinal7 : MinpolyLiftBound) : ExplicitDerivationDiscriminantBound := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ hTwoLeX2 hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := hFinal7 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hTwoLeX2 hTwoLeX2)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ hTwoLeX2
  have hP : HasDyadicPermutationExpansion (toOptionMvPolynomial p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (HasPermutationExpansion.sum2 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have k1_2 := Finset.mem_range.1 hk
      have c : HasDyadicPermutationExpansion (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [toMvOption_monomial]
      exact (c.mul (HasDyadicPermutationExpansion.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (toOptionMvPolynomial p) = 0 := by rw [aeval_option_elim_eq_eval_map2, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (toOptionMvPolynomial p)) = biquadratic_eval_difference_bounds T u := by
    rw [pderiv_none_comm_derivative, aeval_option_elim_eq_eval_map2, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, biquadratic_eval_difference_bounds]
  have key : ∃ g, HasDyadicPermutationExpansion g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      biquadratic_eval_difference_bounds T u ^ (2 * Λ.card) * productOperator δ Λ (aeval x q) = aeval x g := by
    have hSLeSq : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, HasDyadicPermutationExpansion.mono hq (by simp; omega) (by simp; omega), by simp [productOperator]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (HasDyadicPermutationExpansion.intStep H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← pderiv_pow_mul_deriv_sub_eq_aeval δ x (a := none) (b := some i₀) (y := productOperator δ Λ (aeval x q)) (by simp) h1 (fun i n1 neg_one_zpow_mul_self3 => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => neg_one_zpow_mul_self3 (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [productOperator, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [productOperator]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have hScaledCubeLe : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hTwoLeX2 6)
  have b1 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have b2 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (diagonalEqualizer.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (diagonalEqualizer.coord3 i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end Siegel2.ValuationGaloisDescent
end

section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial
theorem assemble_chain_from_inputs (p1 : hMulBound6) (hStep16 : hErrorNonneg2) (sg : IntegerKernelVectorBound) (refl : InverseVariableReflection) (ext : ResiduePowerLifting) (h4 : HeightBoundStatement4) (h6 : EqualizerValuationBound) (prim : SmallPrimitiveElement)
    (additional_joint_input_proof : OrderDiscriminantBound) (exists_derivation_of_transcendence_basis3 : derivationExtends) (integral_bound_of_theta_dependence : ExplicitDerivationDiscriminantBound) : ExplicitSmallValuationElement := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, integral_bound_of_theta_dependence⟩ := integral_bound_of_theta_dependence R₀ hR
  let cubicBound : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (cubicBound W + 1) * cubicBound W * (2 * cubicBound W) + cubicBound W ^ c₀
  let f2 : ℕ → ℕ := fun W => cubicBound W + (cubicBound W + (f1 W + 1) * cubicBound W)
  let powBound : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let hCombined3 : ℕ → ℕ := fun W => powBound W + ((powBound W + f2 W) * powBound W + cubicBound W * cubicBound W) + (cubicBound W + 1) * cubicBound W
  have hCubicPolyBound : GrowthBounds.PolyBoundedBy _ cubicBound := (GrowthBounds.PolyBoundedBy.const _).mul (GrowthBounds.PolyBoundedBy.id2.pow 3)
  have b1 : GrowthBounds.PolyBoundedBy _ f1 := (((hCubicPolyBound.add (GrowthBounds.PolyBoundedBy.const 1)).mul hCubicPolyBound).mul ((GrowthBounds.PolyBoundedBy.const 2).mul hCubicPolyBound)).add (hCubicPolyBound.pow c₀)
  have b2 : GrowthBounds.PolyBoundedBy _ f2 := hCubicPolyBound.add (hCubicPolyBound.add ((b1.add (GrowthBounds.PolyBoundedBy.const 1)).mul hCubicPolyBound))
  have hPowPolyBound : GrowthBounds.PolyBoundedBy _ powBound := (GrowthBounds.PolyBoundedBy.id2.pow _).mul GrowthBounds.PolyBoundedBy.id2
  have hPolyBound14 : GrowthBounds.PolyBoundedBy _ hCombined3 := (hPowPolyBound.add (((hPowPolyBound.add b2).mul hPowPolyBound).add (hCubicPolyBound.mul hCubicPolyBound))).add ((hCubicPolyBound.add (GrowthBounds.PolyBoundedBy.const 1)).mul hCubicPolyBound)
  obtain ⟨c, e₁, hc⟩ := hPolyBound14.ex
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hn₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 0) b₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₁]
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear e₁ hPolyBound14
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O intermediateField B hFieldAux hN hκ hx hIndexJ hC hS hO hB hIndependent
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (baseKernel T) L κ x
  rw [← hFieldAux] at he hu
  set u := ∑ i, (e i : L) * x i with huAux2
  have hi : IsIntegral (baseKernel T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (baseKernel T) intermediateField := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : indexWeight T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have hUMemField : u ∈ intermediateField := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have hTMemField : ∀ i, T i ∈ intermediateField := fun i => intermediateField.algebraMap_mem ⟨T i, var_mem_adjoin T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = cubicBound W := ⟨_, rfl⟩
  have hLinearLeX : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have hTripleProdLeX : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have hFourWLeX : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans hLinearLeX
  have hDegreeSumLeX : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have hOneLeTwoPow : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have hUBound : diagonalEqualizer T u X₂ (2 ^ X) := (diagonalEqualizer.sum2 Finset.univ fun i _ => (((diagonalEqualizer.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((Control.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((Control.exists_aux_bound_of_ack_estimates le_rfl).pow le_rfl).mul (Control.htPos2 X₂))).le (by omega))
  obtain ⟨sd, Δ, hDeltaNe8, -, ⟨b, hBCondition, hb⟩, -⟩ := additional_joint_input_proof _ L T hT u X₂ _ (hOneLeTwoPow X) hUBound
  rw [hN'] at sd hBCondition
  obtain ⟨a, Δ', rfl, hXNotDvdDelta⟩ := (hStep16 _ Δ 0 0 0).2.2 hDeltaNe8
  obtain ⟨δ, hδ⟩ := exists_derivation_of_transcendence_basis3 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using exists_algEquiv_extending intermediateField
  have hCardBLeN : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (baseKernel T) intermediateField L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (indexWeight T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have hMonMemField : ∀ m, mon m ∈ intermediateField := fun m => mul_mem (prod_mem fun i _ => pow_mem (hTMemField i) _) (pow_mem hUMemField _)
  have sp : ∀ k ≤ N, diagonalEqualizer T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (hUBound.pow k).mono (Nat.mul_le_mul_right _ hk) ((Control.htPos2 X).pow (by omega)).2
  have hMonBound : ∀ m, diagonalEqualizer T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (diagonalEqualizer.abelianProd Finset.univ fun i _ => ((diagonalEqualizer.coord3 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => exists_kernel_factorization δ ext refl h4 h6 hT d0 d1 hN hIndexJ hC hS hO hB g hg
    (Δ' ^ (2 * (logBalancedWordCount N t.1).card)) (mul_mem (hMonMemField m) (pow_mem hUMemField t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (logBalancedWordCount N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (logBalancedWordCount N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (hOneLeTwoPow _) (hOneLeTwoPow _)) (hOneLeTwoPow (f1 W))
    (((hMonBound m).mul (sp t.2 (t.2.2.le.trans hCardBLeN))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (logBalancedWordCount N t.1).card ≤ X := (card_log_balanced_le N t.1).trans (hTripleProdLeX _ _ _ (by omega) (by omega) (by omega))
      have hq : HasPermutationExpansion ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have k1_2 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have k2 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bound_mono8 (B := 1) (by positivity) ?_ r1 hDegreeSumLeX (hOneLeTwoPow X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul k1_2 k2 (by positivity) (by positivity)
      have s1 := integral_bound_of_theta_dependence _ L T hT δ 0 d0 d1 u X _ (logBalancedWordCount N t.1) (by omega) (hUBound.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, cartanForm_map_one, complement_mul_add⟩ := (mem_log_balanced_iff (e := p.1) (m := p.2)).1 hp
          have := hTripleProdLeX 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((hBCondition.pow (2 * (logBalancedWordCount N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((Control.eq_zero_of_zsmul_eq_zero X).pow (m := X) (by have := hTripleProdLeX 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (Control.htPos2 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l hLe28 hChoice8 hInput28 binaryField using main
  have hκ' := has_small_quotient_adjoin (algebraicIndependent_tail hT.1)
  have hCardMuEq : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have hCardMuLe : Fintype.card μ ≤ powBound W := by
    rw [hCardMuEq, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, hZRelation⟩ := ratio_scalar_descends sg (algebraicIndependent_tail hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.discriminant_ne_zero_of_adjoint (specialize_first_ne_zero hIndexJ)))
    (fun t => hκ'.discriminant_ne_zero_of_adjoint (by rw [map_pow]; exact pow_ne_zero _ (specialize_first_ne_zero hXNotDvdDelta))) hChoice8 binaryField
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (hLe28 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (hInput28 m t)).2 s).trans (((Control.exists_aux_bound_of_ack_estimates (Y := X) (by omega)).mul ((Control.exists_aux_bound_of_ack_estimates (Y := X) (by omega)).mul
        ((Control.eq_zero_of_zsmul_eq_zero _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [hCardMuEq]; simpa using hIndependent)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have hPsiMemField : Ψ ∈ intermediateField := sum_mem fun m _ => mul_mem (intCast_mem _ _) (hMonMemField m)
  have hMemSubfield : biquadratic_eval_difference_bounds T u ∈ intermediateField := by
    rw [biquadratic_eval_difference_bounds, aeval_eq_sum]; exact sum_mem fun i _ => mul_mem (intermediateField.algebraMap_mem _) (pow_mem hUMemField i)
  have hPsiNeZero : Ψ ≠ 0 := fun e => z0 (eq_zero_of_algebraicIndependent_sum hT.1 u D₀ z e)
  have hPsiBound := diagonalEqualizer.sum2 Finset.univ fun m _ => ((diagonalEqualizer.diagonalEqualizer_intCast (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast hZRelation m)).mul (hMonBound m)
  refine ⟨⟨Ψ * biquadratic_eval_difference_bounds T u, mul_mem hPsiMemField hMemSubfield⟩, fun e => mul_ne_zero hPsiNeZero (aeval_derivative_minpoly_ne_zero3 u) (congrArg Subtype.val e),
    (hPsiBound.mul sd).mono (le_of_eq (by ring)) ((((Control.exists_aux_bound_of_ack_estimates hCardMuLe).mul ((((Control.exists_aux_bound_of_ack_estimates hCardMuLe).mul (Control.htPos2 _)).pow hCardMuLe).mul (Control.htPos2 _))).mul
      ((Control.eq_zero_of_zsmul_eq_zero X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := discrete_of_over_var hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.derivation_valuation_le δ hT.1 d0 d1
  have hValuationLeOne : ∀ (g : L ≃ₐ[baseKernel T] L), ∀ a ∈ integralHull T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.integralHull (integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) ha))
  have hValuationEstimate := vandermonde_coefficient_valuation_bound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => hValuationLeOne _ _ hUBound.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ integralHull T := mul_mem hPsiBound.1 (pow_mem hUBound.1 i)
      obtain ⟨b, hb⟩ := d.embed2 hB M ⟨_, mul_mem hPsiMemField (pow_mem hUMemField i)⟩ fun σ => hO.integralHull (embedding_mem_integral_hull σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.valuation_le_pow_of_approx δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => hValuationLeOne _ _ m1) hb fun k hk => ?_
      have e1 : productOperator δ (logBalancedWordCount N k) (Ψ * u ^ i) = ∑ m, (z m : L) * productOperator δ (logBalancedWordCount N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, diff_op_const_mul δ (δ.map_intCast _)]
      have e2 : productOperator δ (logBalancedWordCount N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (productOperator δ (logBalancedWordCount N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [diff_op_comm_alg_equiv δ _ (derivation_commutes_algEquiv δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.scaled_adjoint_product_nonneg k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_intCast_le_one10 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, hSCondition, hs⟩ := aeval_derivative_minpoly_eq_prod (K := baseKernel T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at hSCondition
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), hSCondition, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans hValuationEstimate
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (hValuationLeOne _ _ hUBound.1)) ((O.valuation_le_one_iff _).1 (hValuationLeOne (g' * g ι) _ hUBound.1))
end Siegel2.FrobeniusProjectiveFiltration
end

section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open NumberField
theorem growth_main : ExistsSmallNondividingPrime := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y hYLower hYBound hYCondition hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : hYLower.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd hYCondition (Nat.prod_primeFactors_dvd hYLower)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ hYLower.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) hYCondition.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have hPowAddOneLe : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have hLcmUptoLe : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans hPowAddOneLe)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have hTwoPowLeProd := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul hPowAddOneLe hLcmUptoLe)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at hTwoPowLeProd
  have hScaledSqLePow : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hYBound 5)
  nlinarith
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
end

section
namespace Siegel2.uniformHeightOrSubspace.I
open MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration
theorem lattice_kernel_generators_bound (p1 : FrobeniusProjectiveFiltration.hMulBound6) (st : FrobeniusProjectiveFiltration.vanishingCriterion) : SmallRelationTransfer := fun m R₀ hR _ => ⟨5, GrowthBounds.le_E_of_le 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX hDataZ f hf e => by
  have a1 := coord_mem_integralClosure h
  have v : ∀ φ : integralClosureSubring T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [val_mul52 φ (pow_mem (natCast_mem _ N) _) (aeval_mem _ a1 f), valuation_pow2 φ (natCast_mem _ N),
      val_aeval6 φ a1]
    simp
  have k1_2 := Nat.mul_le_mul_right Y hX
  have k2 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ hDataZ)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (filtrationScore_le_genericInner h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_mem _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans k2) k2
    (by rw [v, funext h.ev_eq_matrix_expression, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_eval_coord_le h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem degree_bound_of_relation_transfer (r : SmallRelationTransfer) : IndexRelationTransfer := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hg₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) b₁)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h hTwo5 hDataZ => ?_⟩
  obtain ⟨Y, hFourPowLe3, y2, hYPowLeZ⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ hDataZ⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, HasPermutationExpansion f D B → HasPermutationExpansion f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hYPowLeZ _ (((p.mono d le_rfl).sub2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := HasPermutationExpansion.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (boundedPoly_prod T I.u)) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (boundedPoly_prod T I.u')) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, h1, h2, h3, h4, q⟩
    refine ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (HasPermutationExpansion.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := theta_structure_properties c
      have := theta_structure_properties c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end Siegel2.uniformHeightOrSubspace.I
end

section
namespace Siegel2.uniformHeightOrSubspace.pairedRowProduct
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology
theorem integral_poly_degree_exponent_bound (hStep16 : FrobeniusProjectiveFiltration.hErrorNonneg2) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (additional_joint_input_proof : FrobeniusProjectiveFiltration.OrderDiscriminantBound) : BoundedDefiningPolynomialsExist := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hq₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have hEvalS : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, intPolyEval t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have hScaledPowMemBase : ∀ k, (N k * T 0 ^ e k : L) ∈ baseKernel T := fun k => mul_mem (natCast_mem _ _) (pow_mem (var_mem_adjoin T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, FrobeniusProjectiveFiltration.indexWeight T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold FrobeniusProjectiveFiltration.indexWeight
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := baseKernel T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (baseKernel T) {b k}).algebraMap_mem ⟨_, hScaledPowMemBase k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd hDerivEq14 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ hDeltaNe8 hEventually9 hBPrime2 hSplit9 using fun k => (additional_joint_input_proof _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, hDeltaProdEq, hIndexJ⟩ := (hStep16 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => hDeltaNe8 k)
  have hJNeZero : J ≠ 0 := fun h => hIndexJ (h ▸ dvd_zero _)
  have hDeltaDvd : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => hDeltaProdEq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have hExponentLeA : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, succRename n (s k) ∣ succRename n (X 0) ^ e k := fun k => by
    have : IsUnit (succRename n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have hScaledDeltaDvdPow : ∀ k i, i ≤ Y + 1 → succRename n (s k) ^ i * succRename n (Δ k) ∣ succRename n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (hDeltaDvd k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := hExponentLeA k
    omega
  have fs : ∀ k, succRename n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (intToComplexReindex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (succRename n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let evalToSubring : MvPolynomial (Fin (n + 1)) ℤ →+* integralClosureSubring T := (intPolyEval T).codRestrict _ (aeval_mem _ (var_mem_rational_hull T))
  have ev : ∀ k (x : integralClosureSubring T), ((((p k).map evalToSubring).eval x : integralClosureSubring T) : L) = Polynomial.aeval (x : L) (minpoly (baseKernel T) (u k)) ∧
      (((Polynomial.derivative ((p k).map evalToSubring)).eval x : integralClosureSubring T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (baseKernel T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← hDerivEq14,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ evalToSubring (integralClosureSubring T).subtype x, Polynomial.hom_eval₂ _ evalToSubring (integralClosureSubring T).subtype x⟩
  have mem_roots_map_of_eval_eq_zero : ∀ k, ((p k).map evalToSubring).eval ⟨u k, (h k).2.1.mem_adjoin⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X),
    succRename n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (intToComplexReindex_injective n)).2 (mul_ne_zero (X_ne_zero _) hJNeZero)),
    fun k => ?_, fun k => ?_⟩, hIndexJ, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (hScaledDeltaDvdPow k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := hSplit9 k (p k) (hDerivEq14 k)
    obtain ⟨c, hc⟩ := hScaledDeltaDvdPow k 1 (by omega)
    have := congrArg (fun r => (r.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (succRename n (s k)) * (A.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have b1 : ∀ k, HasPermutationExpansion (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : FrobeniusProjectiveFiltration.indexWeight T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (hEventually9 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have b2 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (hStep16 _ J _ _ 0).2.1 a₀ (hDeltaProdEq ▸ (boundedPoly_prod Finset.univ b1).mono b2 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two b2
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp evalToSubring = intPolyEval fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [eval_hom_apply, aeval_X, val_of_cleared_denominator φ (var_mem_rational_hull T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (mem_roots_map_of_eval_eq_zero k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of_cleared_denominator φ (h k).2.1.mem_adjoin, ← hy, map_zero] at e2
    have hEvalMappedS : eval (netParams fun i => val φ (T i)) (succRename n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_comp_intToComplexReindex _) _).trans (hEvalS _ k)
    simp only [AnalyticUniformization.polyEvalAt, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_comp_intToComplexReindex, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hEvalMappedS]
    rwa [Polynomial.eval_map]
  · have hGUMem : g (u k) ∈ integralClosureSubring T := rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) (h k).2.1.mem_adjoin
    have hGUSubEq : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fixes_var]; ring
    have hGUSubNeZero : g (u k) - u k ≠ 0 := by
      rw [hGUSubEq, ← hEvalS]; exact mul_ne_zero (sub_ne_zero.2 hg) ((has_small_quotient_adjoin hT.1).discriminant_ne_zero_of_adjoint (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map evalToSubring).binomExpansion ⟨u k, (h k).2.1.mem_adjoin⟩ (⟨_, hGUMem⟩ - ⟨u k, (h k).2.1.mem_adjoin⟩)
    rw [add_sub_cancel, mem_roots_map_of_eval_eq_zero] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have hUEqNegMulDiff : FrobeniusProjectiveFiltration.biquadratic_eval_difference_bounds T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ hGUSubNeZero (by unfold FrobeniusProjectiveFiltration.biquadratic_eval_difference_bounds; linear_combination -hc')
    obtain ⟨b', hb', hBPrimeRelation⟩ := hBPrime2 k
    obtain ⟨r, hr⟩ := hDeltaDvd k
    have hEvalFactorEq := congrArg (intPolyEval T) hr
    simp only [map_mul, map_pow, eval_hom_apply, aeval_X] at hEvalFactorEq
    refine ⟨-(intPolyEval T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem _ (var_mem_rational_hull T) _) c.2) hb'.mem_adjoin),
      a₀ + 1, ?_⟩
    rw [hUEqNegMulDiff, hGUSubEq] at hBPrimeRelation
    simp only [map_mul, map_pow, hEvalS]
    simp only [eval_hom_apply, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * hBPrimeRelation - (T 0 * aeval T J ^ a₀) * hEvalFactorEq
end Siegel2.uniformHeightOrSubspace.pairedRowProduct
end

section
namespace Siegel2.uniformHeightOrSubspace.I
open Filter Topology Matrix MvPolynomial
open Siegel2.AnalyticUniformization Siegel2.FrobeniusProjectiveFiltration
variable {g M : ℕ}
theorem assemble_bounds (routing_lower_bound : GramDeterminantBounds) (a2 : Siegel2.SecondAuxIndex) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (c0 : AnalyticUniformization.ArithmeticComputability) (hInjective30 : AnalyticUniformization.PointMapInjective) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (rho_inv_mul_rho : AnalyticUniformization.ExistsLocalChart) (p1 : FrobeniusProjectiveFiltration.hMulBound6)
    (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (d1 : BlockDiagonalSymplecticEmbedding) (d2 : SiegelProductProjections) (pr : BoundedModelPairsExist) (re : SmallRelationTransfer) (frameEquations : BoundedDefiningPolynomialsExist) (op : boundedRationalInteriorBall) : DiagonalRestrictionPointExists :=
    fun g M m n lv R₀ hR hRange22 hm₀ hn₀ => by
  classical
  choose 𝓔 hOneLeE5 hKPow E2 using hRange22.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨auxConstant, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := frameEquations n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, HasPermutationExpansion (MvPolynomial.X (none : Option (LayeredIndex g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, HasPermutationExpansion f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨GrowthBounds.has_expansion_X_pow_sub_one _ (by omega), fun c₀ f hf =>
        GrowthBounds.permutation_expansion_mono (hOneLeE5 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * auxConstant), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hn₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hm₀)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hRange22.1.le.1)
    have hPolyBound14 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 (le_refl R₀))
    have hDLePow := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) b₁)
    have hPowBound35 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) b₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact hPolyBound14 _
      | with_reducible exact hDLePow _
      | with_reducible exact hPowBound35 _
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hDataZ => ?_⟩
  have hTwo5 := D.two
  have normExponent : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * auxConstant) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure D.mod
  have hEightMSqPos : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have hCondTauProperties : ∀ j, cond j τ' τ ∈ siegelProof g ∧ thetaConstantAtLevel M (cond j τ' τ) c₀ ≠ 0 ∧
      valueRatio M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have hLocCondition := D.loc.2.2.2.2.1
  obtain ⟨hFourPowLe3, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hTwo5).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : LayeredIndex g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (hTwo5.trans xl) xl
    (pow_mul X _ auxConstant ▸ (normExponent (by omega)).trans hDataZ) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, cartanForm_map_one, complement_mul_add, theta_structure_properties, hQCondition2, hQCondition, hQRelation⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hTwo5 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      filtrationScore_le_genericInner D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul complement_mul_add).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := right_independent_of_basis_change guardedPhi op D.mod (Q := Q) (fun φ i => hQCondition φ i _ (by
    simp [val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) hEightMSqPos (sub_eq_zero.1 (by
      simpa using R I.u _ hFourPowLe3 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, hLocCondition, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, hTZeroMem, hTZeroNeZero⟩ := nz D.ty a1
  obtain ⟨U, u1, hULeMul, hURelation⟩ := rho_inv_mul_rho g M 𝒯 lv c₀ T₀ ((hT _).2 hTZeroMem)
  have n0 : ∀ p ∈ specializationData4 T ξ, eval p.1 (complexify2 (shiftedRenamedPoly J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_reindexed_poly, map_mul, aeval_X, e, val_mul52 φ (a1 _) (aeval_mem _ a1 G)] at h
    exact h2 _ ▸ hTZeroNeZero φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have hUApplied := fun j => b.orbit_classification c0 hInjective30 hAuxInput12 U (Γ := hTwoLeShift g M) (u1 ▸ inf_le_left) (by
    rw [hULeMul, hURelation]; exact fun _ h _ h' => exists_conj_of_coords_eq routing_lower_bound a2 hSum8 lv h h') theta_structure_properties
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have hCoordAnalytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => hCoordAnalytic _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => hCoordAnalytic _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← hKPow c₀ _ (hCondTauProperties j).1 (hCondTauProperties j).2.1 f hf, (hCondTauProperties j).2.2, ← hLocCondition]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_aeval6 φ a1, ← funext h2, val_zero2, aeval_rename] at this
        rw [← this, ← hLocCondition, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, hTZeroMem, n0 p hp.2 h j⟩
      rw [hULeMul, hURelation]
      exact ⟨_, chart_mem_and_coords hSum8 hTZeroMem.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [hULeMul, hURelation] at hUApplied
  have p0 : (netParams fun i => val ev (T i), S) ∈ specializationData4 T ξ := ⟨ev, rfl, fun i => (D.mod.ev_eq_matrix_expression i).symm⟩
  have p1' : eval (netParams fun i => val ev (T i)) (complexify2 (shiftedRenamedPoly J)) ≠ 0 := fun h => cartanForm_map_one (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (hProductBound Z ((normExponent (by omega)).trans hDataZ)) ((eval_reindexed_poly _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := exists_pow_eval_lower_bound routing_lower_bound a2 hSum8 hAuxInput12 c0 c2 d1 d2 pr lv cartanForm_map_one (size p1 (rename6 (hProductBound _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwo5).le) (normExponent (Nat.le_add_right _ _))))
    ((p1 _ J _ _ complement_mul_add).1.trans (normExponent (by omega))) theta_structure_properties hQCondition2 (normExponent (by rw [Fintype.card_fin]; omega)) hQRelation b
    (fun p hp => ⟨hp.1.trans hLocCondition, hp.2⟩) hUApplied (v₀ := fun j => upperTriangularCoords (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, chart_mem_and_coords hSum8 hTZeroMem.1 (hCondTauProperties j).1 (hCondTauProperties j).2.1 (hCondTauProperties j).2.2 (n0 _ p0 p1' j)⟩
  have hCondTauAux := ((d2 g).2.2.2 fun j => upperTriangularCoords (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (hCondTauAux false)).trans ((hSum8 g).1 τ D.loc.1),
    (congrArg sym (hCondTauAux true)).trans ((hSum8 g).1 τ' D.loc.2.1), rfl⟩
end Siegel2.uniformHeightOrSubspace.I
end

section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}
theorem exists_exponent_absorbing_bounds (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have hPolyBound14 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have hDLePow : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) b1 m)
  have hPowBound35 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := GaloisActionOnDomainPoints.add_le_pow_add_add_one hW b1 (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) hPolyBound14 (GaloisActionOnDomainPoints.mul_le_pow_add6 hW h3 b1 b2))
  have hOneLePowZero : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW hDLePow hPowBound35) hPolyBound14) c) (Nat.le_add_right _ _),
    GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) (hk.trans (GaloisActionOnDomainPoints.natCast_le_pow hW k))
      (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (by positivity) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW hDLePow hOneLePowZero) hPowBound35) hOneLePowZero)) (Nat.le_add_left _ _)⟩
theorem projective_bound (routing_lower_bound : GramDeterminantBounds) (p1 : FrobeniusProjectiveFiltration.hMulBound6) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : GrowthBounds.ReducedEntryBoundFromIntegralSize) : LiftedSourceBounds := by
  rintro g M m n - R₀ hR ⟨hLevel, hLevelAux, -⟩ hm₀ -
  have hM := hLevel.scaled_adjoint_product_nonneg
  have hC := hSizeBound9 g M R₀ hLevel
  obtain ⟨e, e₁, he⟩ := exists_exponent_absorbing_bounds m R₀ (GrowthBounds.E 4 R₀)
  refine ⟨e, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 4 hm₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 4 (le_refl R₀))
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) (le_refl (GrowthBounds.E 4 R₀)))
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 4) hR ?_)
    rw [e₁]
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ polynomialGrowthLiftSubring hX hY hParamBound W hW p hp ⟨q, a, q0, cartanForm_map_one, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := hParamBound.periodPoints2 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_finSuccEquiv_apply]
  have hValXi : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (mem_closure_of_nat_mul_mem polynomialGrowthLiftSubring.pos (polynomialGrowthLiftSubring.hs i).1), FrobeniusProjectiveFiltration.val_natCast2, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, hPSpec⟩ := h3 _ L T polynomialGrowthLiftSubring.basis _ (polynomialGrowthLiftSubring.hs i).1
      have hPhiBound := eval_specialization_eq_zero φ (polynomialGrowthLiftSubring.hs i).mem_adjoin (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hValXi] at hPhiBound
      have := GaloisActionOnDomainPoints.scaled_root_isIntegral_degree_le a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (hPSpec _ _ (one_le_pow₀ one_le_two) (polynomialGrowthLiftSubring.hs i) k)).1) _ hPhiBound
      exact ⟨this.1, this.2.trans (a2 ▸ filtrationScore_le_genericInner polynomialGrowthLiftSubring i)⟩
  obtain ⟨k, k1_2, k2, hKCondition⟩ := GaloisActionOnDomainPoints.exists_finite_field_containing _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast polynomialGrowthLiftSubring.pos.ne')
  have hPMem : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (hKCondition i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hKAdmissible : ThetaAndLieBounds.Support2 M k (zilber_pink_main p.2) := ⟨hτ, k1_2, hz ▸ hPMem _, fun c₁ c => by
    have := div_mem (hPMem (I.u c)) (hPMem (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, valueRatio, valueRatio, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : ThetaAndLieBounds.HasIntegralHeightBound M k (zilber_pink_main p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / thetaConstantAtLevel M (zilber_pink_main p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← valueRatio, ← (hr c).1, mul_assoc]
    refine ⟨hKCondition _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have hValCompSigma : ∀ x ∈ integralClosureSubring T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx, FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx]; rfl
    have b1 := (polynomialGrowthLiftSubring.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [hValCompSigma _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [hValCompSigma _ (polynomialGrowthLiftSubring.hs _).mem_adjoin, hValXi] at b1
    have b2 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := he X Y _ W hX hY hW (by simpa using k2)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := hLevelAux _ k _ hKAdmissible ho
  obtain ⟨γ, hγ⟩ := hLevel.red.1 _ hτ
  obtain ⟨hCompLeft, hCompRight⟩ := (hComp11 g γ _).2 M _ _ k hLevel.base hM hKAdmissible
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [imagPartMatrix, show sym (act5 γ (blockComponent3 false p.2.1)) = _ from sym_of_isSymm (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).1.1]
  exact ((hC _ k _ (hLevel.red.2.1 _ hγ) hCompLeft (hCompRight _ ho) i j).trans neg_one_zpow_mul_self3).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end Siegel2.uniformHeightOrSubspace.R
end

section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}
theorem exists_exponent_for_level_bounds (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (Nat.cast_nonneg l) (GaloisActionOnDomainPoints.natCast_le_pow hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.natCast_le_pow hW (m + 1)) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.natCast_le_pow hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem theta_scheme_exponent_bound (H : AdaptedProfileScheme) : GeneralPositionBoundedGenerators := by
  intro g M m n level hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := exists_exponent_for_level_bounds g m
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hm₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₁]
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G polynomialGrowthLiftSubring hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ level
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := scheme_and_char_of_embedding H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := scheme_and_char_of_embedding H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := equalizer_bounds_roots_and_scaled hM h4 hl (ValuationGaloisDescent.scheme_const_mul s1 N) fun b c hc => by rw [s2 b c hc]; exact polynomialGrowthLiftSubring.hs _
  obtain ⟨-, p'⟩ := equalizer_bounds_roots_and_scaled hM h4 hl (ValuationGaloisDescent.scheme_const_mul t1 N) fun b c hc => by rw [t2 b c hc]; exact polynomialGrowthLiftSubring.hs _
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := hc X l hX
  have hPowProductLe : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two neg_one_zpow_mul_self3
  let x : (Fin m ⊕ Unit) ⊕ ((SymplecticIndex g → Fin (4 * l)) ⊕ (SymplecticIndex g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (baseKernel T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (baseKernel T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a polynomialGrowthLiftSubring.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨b1, b2⟩ := mem_intermediateField_of_generators hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, hPolyBound14⟩ := mem_intermediateField_of_generators hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ polynomialGrowthLiftSubring.pos (hx (.inl (.inl i))), b1 k, b2 a, hPolyBound14 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (polynomialGrowthLiftSubring.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) hPowProductLe
    · exact (p' _).mono (by omega) hPowProductLe
end Siegel2.uniformHeightOrSubspace.R
end

section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace
open Siegel2.FrobeniusProjectiveFiltration (baseKernel)
theorem level_exponent_bound_of_aut (theta_values_galois_transform : GaloisConjugationStatement) (aut : F.domainAutomorphismProperties) (t0 : ThetaTranslationAndLevelMonotonicity) : FiniteDegreeBound := by
  intro g M m n lv R₀ hR hRange22 _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)))), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hRange22.1.le_bound)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hRange22.1.le.1)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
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
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G normExponent hTwoLeX2 hMass ⟨⟨s1, s2, n1, neg_one_zpow_mul_self3, hSplit, hSumEq⟩, mem_roots_map_of_eval_eq_zero, hSymp⟩
  have hScaledLSqPos : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨hScaledLSqPos.ne'⟩
  have pr := isPrimitiveRoot_ex_inv hScaledLSqPos
  have al : Algebra.IsAlgebraic (baseKernel T) L := normExponent.basis.isAlgebraic_field
  have hFieldCountable : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [mem_roots_map_of_eval_eq_zero, mem_roots_map_of_eval_eq_zero, rootOfUnity_eq_ex_pow, rootOfUnity_eq_ex_pow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : AuxVar2 g → L) τ, (∀ a, G.j (U a) = modular_uniform_below_budget l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ValuationGaloisDescent.range_finite_of_periodic U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact theta_value_congr_of_dvd_sub t0 hMass _ _ fun i => ⟨b i, by simp⟩)
  have hCombined3 := ((f1.union (f2 _ _ fun a => (hSymp a).1)).union (f2 _ _ fun a => (hSymp a).2)).to_subtype
  let E := IntermediateField.adjoin (baseKernel T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (baseKernel T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition2.K, ← Set.union_assoc, ← Set.union_assoc]
  have hFiniteDimE : FiniteDimensional (baseKernel T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have hMemSubfield : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := finrank_le_card_of_embedding_labels (D := Fin (32 * l ^ 2) × Datum2 g M l × Datum2 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = slotDegree c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = slotDegree c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := exists_complex_aut_extending aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := exists_galois_slot_formula theta_values_galois_transform t0 lv hMass s1 n1 (σ := s) (hSplit ▸ fx _) fun c => (hSumEq c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := exists_galois_slot_formula theta_values_galois_transform t0 lv hMass s2 neg_one_zpow_mul_self3 (σ := s) (hSplit ▸ fx _) fun c => (hSumEq c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, mem_roots_map_of_eval_eq_zero, rootOfUnity_eq_ex_pow, map_zpow₀, e],
        fun a h => by rw [hs, (hSymp a).1, hd], fun a h => by rw [hs, (hSymp a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (baseKernel T) E K, (Module.finrank_mul_finrank (baseKernel T) E K).ge.trans ?_⟩
  have b1 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have b2 : Fintype.card (Datum2 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left b1 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (normExponent.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2)))
end Siegel2.FrobeniusInputs
end
