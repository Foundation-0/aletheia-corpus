/- Reading edition
Bounds the weighted exponential series ∑ (2(k+1)+3)ⁿ e^(−k) by a uniform power of two,
then combines this with a cell assignment cover to prove a polynomial bound on fundamental
cover counts.
-/

import P.PureShimura.C.CountingNilpotentDisplacements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.P.PolynomialExponentialSumBound
import P.PureShimura.C.CellAssignmentAndKernelStatements
import P.PureShimura.F.FundamentalCoverCountBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachSource {Sₜ Target8} {Index5 : Type} {weights13 : Index5 → ℝ} {n : Index5 → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights13 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) Target8] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights13 fun idx9 => PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) Target8 := instApprox
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproachTarget {Sₜ Target8} {Index5 : Type} {weights13 : Index5 → ℝ} {n : Index5 → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights13 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) Target8] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights13 fun idx9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) Target8 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachE2 {Sₜ Target8} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e2 n)) Target8] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e2 n)) Target8 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachQuadBound {Sₜ Target8} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) Target8] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) Target8 := instApprox
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {n : ℕ} {D : Datum2} {x y v p : Vec2 D.n ℝ} {T : ℝ}
theorem weighted_exp_series_le_two_pow (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (r : ℕ) => ∀ K, ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 2 ^ r := by
  exact ⟨n ^ 2 + 2 * n + 5, PureShimuraBounds2.W.PolyExpSumBound.sum_poly_exp_le n⟩
theorem fundamental_cover_count_of_cell_cover (u : CellAssignmentCover) : fundamentalCoverCountBound := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 0 n
  obtain ⟨r, hr⟩ := weighted_exp_series_le_two_pow n
  refine ⟨(c + 1) * (e2 n + (hIdem4 n + 3 * n + 6 + 3) * n + 4 + r) + (14 + 10 * n), fun D X l s d => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D X l s d l
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (X + 2) ^ (c + 1) := ⟨_, rfl⟩
  have t : 2 ≤ T := hT ▸ Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero)
  have t0 : 0 < T := by linarith
  choose S s1 s2 mulVec_eq_zero_of_det_ne_zero using exists_finset_cover_configs l t
  obtain ⟨p, m, e1, hEnumBound, hEnumProperty⟩ := exists_enumeration_of_weighted_sets S (fun k => ⌊Real.exp k / (6 * T)⌋₊ + 1) D.y₀ fun K => le_trans (by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a : (((⌊Real.exp k / (6 * T)⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ T ^ 4 * Real.exp (-k) := by
      refine (inv_anti₀ (by positivity) ((Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ _).symm)).trans ?_
      rw [inv_div, Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ zero_le_two t 3]) (by positivity)
    exact (mul_le_mul (s1 k) a (by positivity) (by positivity)).trans_eq (by ring))
      (mul_le_pow_add5 t (le_refl (T ^ (e2 n + (hIdem4 n + 3 * n + 6 + 3) * n + 4))) ((hr K).trans (pow_le_pow_left₀ zero_le_two t r))
        (Finset.sum_nonneg fun _ _ => by positivity))
  refine ⟨p, m, fun y hy => ?_, fun i => ?_, fun s => (hEnumProperty s).trans ?_⟩
  · obtain ⟨T', -, -, t2, x, h, g⟩ := u y hy
    obtain ⟨k, P, φ, w⟩ := exists_data_of_bounded l g (T := T) (hT ▸ le_trans (by exact_mod_cast t2) (pow_le_pow_of_le6 Y c.le_succ))
    obtain ⟨γ, a, q, b, w⟩ := mulVec_eq_zero_of_det_ne_zero k _ w
    obtain ⟨i, rfl, e⟩ := e1 k q b
    exact ⟨γ, a, i, e ▸ Nat.succ_pos _, w⟩
  · rcases hEnumBound i with ⟨a, b⟩ | ⟨k, a, b⟩
    · exact ⟨a ▸ mem_connectedComponentIn D.mem, fun _ _ => by simp [b]⟩
    obtain ⟨w, ⟨-, a1, -, v, a2, a3, hVWitness, hVAux⟩, e⟩ := s2 k _ a
    rw [e] at a1 hVAux
    rw [b]
    refine ⟨a1, fun y => convolveMatrix l (by exact_mod_cast Nat.le_add_left _ _) a1 a2 a3 (fun z => hVWitness fun o => z ?_) ?_⟩
    · rw [o, Nat.cast_zero, Real.exp_zero, Nat.floor_eq_zero, div_lt_one (by positivity)]
      linarith
    · have f := Nat.floor_le (show 0 ≤ Real.exp k / (6 * T) by positivity)
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left f (by norm_num)) 2) hVAux ((height_bound_of_offdiag a1).nonneg8 _)
        (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (inv_le_one_of_one_le₀ (show 1 ≤ T by linarith)))
      rw [Real.exp_neg]
      field_simp
  · rw [hT, ← pow_mul]
    exact pow_le_pow_of_le6 Y (Nat.le_add_right _ _)
end PureShimura2.SubdataAndModularForms.U
