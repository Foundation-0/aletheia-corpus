/- Reading edition
Combines numerous imported component statements, covering dimension formulas, heights,
transfers, bases and volumes, into the final top-level conclusion of the development.
-/

import P.PureShimura.P.PadicResidueApproximation
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CenterConfigurationAssembly
import P.PureShimura.P.PolynomialBoundCombinators
import P.PureShimura.N.NumericalDomainAndReductionBounds
import P.PureShimura.F.FundamentalCoverCountBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation MeasureTheory RealInnerProductSpace
open W (FrameworkConditions realSquareMatrix reindexRat approxClosure IsReduced2)
open Siegel2.FrobeniusProjectiveFiltration.Height3 (encodedChartWitness)
open H.SpecializationSeparation (pow_const3)
theorem main_theorem_of_components5 (tensor2 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (num : NumericalDomainBounds) (hFrame25 : ReductionTheoryBounds) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (tr : HasPairedFlagTransfer) (coordForm : EmbeddingConjugacy) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (derivation_kernel_of_local_constancy : DerivationKernelCondition)
    (approximate_nilpotent_ad_exp : ArithmeticElementsLiftToSiegel) (uniform_bound_implication : fundamentalCoverCountBound) (lieCenter : BoundedGeneratorAlgebraField) : BoundedRationalFrameApprox := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, hS0, hS0Spec⟩ := cut.chartData2
  obtain ⟨r, hr, hRSpec, Z₀, T₀, hz⟩ := exists_small_prime_torsion_values hS0
  obtain ⟨hFinite, hRel⟩ := effective_adic_degree_bound T₀ hz
  obtain ⟨d, hD⟩ := ModularFunctionBounds.GaloisTransferData.exists_spread_gain_along_inclusion num lieCenter s₀ hS0Spec n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, hFrame25⟩ := hFrame25 n
  obtain ⟨primeData, uniform_bound_implication⟩ := uniform_bound_implication n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := explicit_nested_bound_le_pow n r d c1 c2 hFinite primeData
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh hDegBound => ?_⟩
  obtain ⟨Z', ν, T, n1, hZSpec, hTSpec, hSampleSpec⟩ := hRel D ι X b
  replace hD := hD D ι X sp le b
  replace hFrame25 := hFrame25 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := uniform_bound_implication D X le sp b.2.2.2.2.1
  have hu := fun α => realMatrix_mem_framework_of_mem (r := r) (α := α) (by omega) fun α q => inner_frame_apply_eq_matrix_sum D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize reindexRat ι y₀ = y at hD hDegBound ⊢
  have hy := hD.1
  have nn : ∀ v, 0 ≤ hPolar D y v := fun v => (mem_periods_of_mem_domain hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + primeData) ^ c1 * E + 1) * (1 + primeData) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ primeData = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, domainSeparation D x' x ≤ primeData ^ 2 → ∀ v, 0 ≤ hPolar D x' v → hPolar D x v ≤ ((1 + primeData) ^ c1 : ℕ) ^ 2 * hPolar D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg primeData, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have hStep : ∀ (Z' : ℕ) x, IsReduced2 D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.level2 3, γ ≠ 1 →
      1 ≤ W * domainSeparation D x (act2 γ x) := fun Z' x a l γ m n => (((hFrame25 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((mem_periods_of_mem_domain a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, hAlphaSpec⟩ := exists_residue_approx_element (of_basis_and_gram_bounds gatherAt routing_lower_bound) derivation_kernel_of_local_constancy approximate_nilpotent_ad_exp sp hRSpec T n1 hZSpec hTSpec hu hy ⟨h, hh⟩ (c := primeData) (V := (X + Z + 2) ^ primeData)
    (R := (1 + primeData) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (isAut_unipotent_real g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((tensor2 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [domainPairMatrix_invariant] at this
        exact this (nn v)
      exact (FinitenessEstimates.encodedChartWitness.twistedKillingForm_action_invariant (isAut_unipotent_real g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ hStep _ y hD (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ hStep Z _ hDegBound (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨equivariant_of_uniformResidues a1, hu α a1, (bounded_denominator_of_norm_le a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ hFinite) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ hFinite ≤ (4 * Y) ^ (hFinite * 4) * (X + Z + 2) ^ hFinite := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((hSampleSpec g _ a2).trans (by exact_mod_cast this)) 1
  have hLeE : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (hAlphaSpec v) hZNonneg).trans (mul_assoc _ _ (hPolar D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end PureShimura2.SubdataAndModularForms.M
