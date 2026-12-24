/- Reading edition
Produces a transported family of total mass log p realizing weighted supports as fibre
values, then bounds the distance from the branch-space interpolation to the clamped pair.
-/

module
public import P.ZeroEstimates.W.WeightSplittingAndFibreDistance
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PrimeShiftInvariantBranchPoints
public import P.PrimeCoordinates.B.BranchInterpolationAndNormDefect

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightProfileAndTransport
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ImportedGap

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)

theorem projective_vector_support_below_two (v : OnePoint (ZMod p)) : supportBelow p 2 (projectiveVector v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem exists_transport_weighted_support {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂)) :
    ∃ B : TransportedFamily p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, isAdmissibleWeight p γ → (∀ c : ZMod p, ImportedGap.ratio_scalar_descends B γ c = D.digitPartition γ fun ω => e₁ ω + c * e₂ ω) ∧
        ImportedGap.ratio_scalar_descends B γ OnePoint.infty = D.digitPartition γ e₂ := by
  set E : Fin 2 → SampleDomain → ZMod p := ![e₁, e₂] with hEDef11
  have hE : Uniform2 fun ω α => E α ω := by
    have h := he.comp (uniform_fibers_equiv (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [hEDef11, finTwoArrowEquiv]
  obtain ⟨witness, hWitness⟩ := Uniform2.exists_signed_digit_expansion2 hE
  obtain ⟨B, hBEq, hF, -, -⟩ := D.exists_model_for_coordinate_family hE hWitness
  refine ⟨B, by rw [hBEq]; exact D.measure_finite_support_mass.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [ImportedGap.ratio_scalar_descends, hF γ _ hγ (projective_vector_ne_zero _) (projective_vector_support_below_two _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projectiveVector, e, hEDef11, Finsupp.single_apply]
  · rw [ImportedGap.ratio_scalar_descends, hF γ _ hγ (projective_vector_ne_zero _) (projective_vector_support_below_two _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projectiveVector, e, hEDef11, Finsupp.single_apply]

theorem fibre_interp_weighted_support_dist_le {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hVanishAbove : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂))
    (s : ℤ) :
    dist (hDataZ p (LevelStepLifting.branchSpace k) (fun v => D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.digitPartition (f - reduceProfile k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := exists_transport_weighted_support D he
  have hc : Function.Injective fun i : Fin k => ((LevelStepLifting.branchSpace k i : ℤ) : ZMod p) :=
    LevelStepLifting.nodeIndex_cast_injective (ZMod p) p hkp
  have hN : (WeightedStepFiberCompatibility.threeBranchMatrices p (LevelStepLifting.branchSpace k)).card = k := WeightedStepFiberCompatibility.card_prime_projective_line hc
  have hSumEq : hDataZ p (LevelStepLifting.branchSpace k) (fun v => D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      fibreInterp p (WeightedStepFiberCompatibility.threeBranchMatrices p (LevelStepLifting.branchSpace k)) (ImportedGap.ratio_scalar_descends B f) (WeightedStepFiberCompatibility.branchSpace p s) := by
    apply WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp
    intro i
    show ImportedGap.ratio_scalar_descends B f ((((LevelStepLifting.branchSpace k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [LevelStepLifting.branchSpace]
    push_cast
    ring
  rw [hSumEq, ← (hl _ (admissible_shave_step k hf)).1, ← (hl _ (admissible_sub_shave_step k hf)).2]
  have h := dist_fibreInterp_le B (WeightedStepFiberCompatibility.threeBranchMatrices p (LevelStepLifting.branchSpace k)) (by omega) (s : ZMod p) hm hf hfμ hhi hVanishAbove
  rw [hN] at h
  exact h

end ZeroEstimates.WeightProfileAndTransport
