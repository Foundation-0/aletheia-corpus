/- Reading edition
Uses countability and finite reindexing to select sets of finite-place parameters
satisfying simultaneous generic conditions for admissible widths and balanced pairs.
-/

module

public import P.Auxiliary.S.ShearSupportWitnessAndLimits
public import P.Auxiliary.H.HeightModelWeightAndGramEstimates
public import P.Auxiliary.P.ProjectionDefectAndFlatness
import P.Auxiliary.D.DegreeBalanceAndGenericShearSlopes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)

private theorem exists_jointBoxLaw {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.AdmissibleLogWidth (z α)) :
    ∃ Z, R.JointBoxLaw Z z :=
  (GrowthScale.exists_independent_box_extension (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem generic_for_countable_widths {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → IntegerProcess) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.JointBoxLaw Z z → R.ForGenericSequence (Q m Z z)) : R.ForGenericSequence fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.AdmissibleLogWidth (z α)) → ∃ Z, R.JointBoxLaw Z z ∧ Q m Z z P := by
  refine .all fun m => .forall_mem_countable (Set.countable_pi fun _ => count) fun z _ => .imp_of_const fun hz => ?_
  obtain ⟨Z, hDataZ⟩ := exists_jointBoxLaw hz
  exact (h m Z z hDataZ).mono fun P hP => ⟨Z, hDataZ, hP⟩

private theorem exists_reindexed_jointBoxLaw {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → IntegerProcess) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.AdmissibleLogWidth (z α)) → ∃ Z, R.JointBoxLaw Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → IntegerProcess), R.JointBoxLaw Z₀ (z ∘ e.symm) ∧ R.JointBoxLaw (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, hZMem11, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hDataZ.2.1 _
  exact ⟨_, e, Z₀, hZMem11, by simpa [Function.comp_def] using hZMem11.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem generic_defect_vanishes_on_widths : R.ForGenericSequence fun P => S.heightModel.DefectFreeFamilies (.fin P) 𝔖 := by
  have hGeneric8 := generic_for_countable_widths count (Q := fun _ Z _ P => S.heightModel.DefectVanishesOn (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hDataZ => ScaledLimitSetup.isFlat_range_of_graded (.of_joint_box_law hDataZ)
  refine (hGeneric8.and2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨h, hP⟩ σ _ Z z hDataZ hz => ?_
  obtain ⟨m, e, Z₀, hZMem11, hDependsRight, clean⟩ := exists_reindexed_jointBoxLaw h hDataZ hz
  exact S.heightModel.isFlat_range_of_same_level hP hDependsRight hDataZ (S.heightModel.isFlat_range_comp_equiv (.of_joint_box_law hZMem11) e clean)

private theorem generic_defect_vanishes_on_sum_pair2 : R.ForGenericSequence fun P => ∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.heightModel.DefectVanishesOn (.fin P) (Set.range (S.heightModel.K ![Z 0 + Z 1, Z 0])) := by
  have hGeneric8 : R.ForGenericSequence fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.AdmissibleLogWidth (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.JointBoxLaw Z z ∧ S.heightModel.DefectVanishesOn (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .forall_mem_countable (Set.countable_pi fun _ => count) fun z _ => .imp_of_const fun hz => .imp_of_const fun hScaleSeparation => ?_
    obtain ⟨Z, hDataZ⟩ := exists_jointBoxLaw hz
    exact (ScaledLimitSetup.isFlat_range_of_graded (HeightModel.graded_add_pair hDataZ hScaleSeparation)).mono fun P hP => ⟨Z, hDataZ, hP⟩
  refine (hGeneric8.and2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨h, hP⟩ Z z hDataZ hz hScaleSeparation => ?_
  obtain ⟨Z₀, hZMem11, clean⟩ := h z hz hDataZ.2.1 hScaleSeparation
  exact S.heightModel.isFlat_pair_of_same_level hP hZMem11 hDataZ hScaleSeparation clean

private theorem generic_balanced_width_pairs (hn : 0 < R.n) : R.ForGenericSequence fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    ScaledLimitSetup.DegreeBalance R w w' → S.heightModel.ForwardStep (.fin P) 𝔖 w w' := by
  have hGeneric8 := generic_for_countable_widths count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → ScaledLimitSetup.DegreeBalance R (z α) (z γ) →
      S.heightModel.shearInvariant (.fin P) (asIntegerSequence P) Z α γ)
    fun _ _ _ hDataZ => .all fun _ => .all fun _ => .imp_of_const fun hNonzero => .imp_of_const fun hDegreeBalance => ScaledLimitSetup.generic_finite_shear_of_balance hn hDataZ hNonzero hDegreeBalance
  refine (hGeneric8.and2 GrowthScale.eventually_mem_prime_range).mono fun P ⟨h, joinShiftedUnit⟩ w hw w' hw' hDegreeBalance σ _ _ Z z α γ a hNonzero hDataZ hα hγ hCond ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact hCond δ h₁ h₂
  obtain ⟨m, e, Z₀, hZMem11, hDependsRight, step⟩ := exists_reindexed_jointBoxLaw h hDataZ hz
  have size := Exists.intro _ (hDegreeBalance.coordinate2 hDependsRight hNonzero joinShiftedUnit)
  exact S.heightModel.shearInvariant_of_same_level (GrowthScale.withinBounds_of_mem_prime_range joinShiftedUnit) hDependsRight hDataZ hNonzero size (S.heightModel.shearInvariant_comp_equiv (.of_joint_box_law hZMem11) e hNonzero
    size (step _ _ (e.injective.ne hNonzero) (by simpa using hDegreeBalance))) a ha

omit count in
theorem curve_point_gives_solution (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.primeWindow i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.heightModel.Good 𝔖 P := fun _ count =>
  ((S.generic_defect_vanishes_on_widths count).and2 ((S.generic_defect_vanishes_on_sum_pair2 count).and2 (S.generic_balanced_width_pairs count hn))).exists_finset_witness
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
