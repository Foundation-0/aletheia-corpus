/- Reading edition
Expresses cone points of window scaled tables through the lifting map with level
increments, using telescoping sums of antitone sequences to recover the coefficients.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.T.TrivialPrimePowerCombination
import P.CoordinateModels.W.WindowWeightApproximation
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

private theorem cutOut_scaled_increment {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (i : Fin (r + 1))
    (m : ℕ) : ZeroEstimates.cut2 p (windowProfileFamily2 c U i m - windowProfileFamily2 c U i (m + 1)) = (c i m - c i (m + 1)) • AuxiliaryTheory.CoordinateModels.indicatorWeight U := by
  funext μ
  simp only [ZeroEstimates.cut2, windowProfileFamily2]
  by_cases h : μ ∈ admissibleWindow p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : AuxiliaryTheory.CoordinateModels.indicatorWeight U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem cone_scaled_eq_lifting {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ admissibleWindow p) {E : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) :
    ZeroEstimates.Cone.coneSum2 S n (windowProfileFamily2 c U) E = S.primePowerCombination (AuxiliaryTheory.CoordinateModels.indicatorWeight U) n (fun α ω => E ω α) (ZetaTheory.ProjectiveLineShells.shiftIncrement n c) := by
  have hpf : isWindowWeight p (AuxiliaryTheory.CoordinateModels.indicatorWeight U) := isWindowWeight_identityIndicator hU.measurableSet hUI
  simp only [ZeroEstimates.Cone.coneSum2, ZeroEstimates.layeredDigitSum, AuxiliaryTheory.CoordinateModels.Scheme2.primePowerCombination]
  refine AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_congr fun α _ => ?_
  have hEAtAlphaNondeg : Uniform2 fun ω => E ω α := ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE).1 α
  calc coneSum (Finset.range n) (fun m => S.G (ZeroEstimates.cut2 p (windowProfileFamily2 c U α m - windowProfileFamily2 c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = coneSum (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (AuxiliaryTheory.CoordinateModels.indicatorWeight U) n (m + 1)
          fun ω => E ω α) :=
        AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_congr fun m hm => by
          rw [cutOut_scaled_increment hUI α m, S.generator_smul_weight hpf _ (Finset.mem_range.1 hm) hEAtAlphaNondeg]
    _ = coneSum Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (AuxiliaryTheory.CoordinateModels.indicatorWeight U) n (j + 1)
          fun ω => E ω α) :=
        AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.box_sum_range_eq_fin (S.generator_cone_flat_polar_fixed hEAtAlphaNondeg).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem telescoping_antitone_sum (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hkm2 ih =>
    rw [Finset.sum_Ico_succ_top hkm2, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem sum_shiftIncrement_tail {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), ZetaTheory.ProjectiveLineShells.shiftIncrement n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then ZetaTheory.ProjectiveLineShells.shiftIncrement n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := telescoping_antitone_sum (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end ZetaTheory.ProjectiveLineShells
