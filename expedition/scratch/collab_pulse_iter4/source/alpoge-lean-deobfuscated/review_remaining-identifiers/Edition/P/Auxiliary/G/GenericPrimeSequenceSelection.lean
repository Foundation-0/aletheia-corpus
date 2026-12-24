/- Reading edition
Shows that properties holding generically for each box law extend to countable families of
growth profiles, and deduces existence of eventually admissible prime choices satisfying
the required base change conditions.
-/

module
public import P.Auxiliary.S.ShearSupportWitnessConstruction
public import P.Auxiliary.H.HeightModelWeightsAndGramDistances
public import P.Auxiliary.H.HeightModelPairingDefect
import P.Auxiliary.D.DegreeBalanceAndGapLowerBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

private theorem forGeneric_forall_countable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → IntegerProcess) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.JointBoxLaw Z z → R.ForGenericSequence (Q Z z)) : R.ForGenericSequence fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.AdmissibleLogWidth (z α)) → ∃ Z, R.JointBoxLaw Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.ForGenericSequence fun P => (∀ α, R.AdmissibleLogWidth (y α : ℕ → ℝ)) →
      ∃ Z, R.JointBoxLaw Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    GrowthScale.ForGenericSequence.imp_of_const fun hy => by
      obtain ⟨Z, hDataZ, -⟩ := GrowthScale.exists_independent_box_extension (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ hDataZ).mono fun P hP => ⟨Z, hDataZ, hP⟩
  exact (GrowthScale.ForGenericSequence.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem generic_finite_place_of_countable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ForGenericSequence fun P => S.exists_geometric_base_change.DefectFreeFamilies (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.ForGenericSequence fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.AdmissibleLogWidth (z α)) →
      ∃ Z, R.JointBoxLaw Z z ∧ S.exists_geometric_base_change.DefectVanishesOn (.fin P) (Set.range (S.exists_geometric_base_change.K Z)) :=
    fun m => forGeneric_forall_countable count m fun Z _ hDataZ =>
      Sieve2.isFlat_range_of_graded (S := S) (HeightModel.StructuralData.of_joint_box_law hDataZ)
  refine ((GrowthScale.ForGenericSequence.all hm).conj2 GrowthScale.generic_finite_withinBounds).mono fun P hP => ?_
  intro σ _ Z z hDataZ hz
  obtain ⟨hP, hPSub⟩ := hP
  let e := Fintype.equivFin σ
  have hPowLe30 : R.JointBoxLaw (Z ∘ e.symm) (z ∘ e.symm) := hDataZ.comp e.symm.toEmbedding
  obtain ⟨Z₀, hZMem8, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) hPowLe30.2.1
  have h := S.exists_geometric_base_change.isFlat_range_comp_equiv (HeightModel.StructuralData.of_joint_box_law hPowLe30) e (S.exists_geometric_base_change.isFlat_range_of_same_level hPSub hZMem8 hPowLe30 hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem generic_defect_vanishes_on_sum_pair {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ForGenericSequence fun P => ∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.exists_geometric_base_change.DefectVanishesOn (.fin P) (Set.range (S.exists_geometric_base_change.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := forGeneric_forall_countable count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.exists_geometric_base_change.DefectVanishesOn (.fin P) (Set.range (S.exists_geometric_base_change.K ![Z 0 + Z 1, Z 0])))
    fun Z z hDataZ => GrowthScale.ForGenericSequence.imp_of_const fun hz => Sieve2.isFlat_range_of_graded (S := S) (HeightModel.graded_add_pair hDataZ hz)
  refine (h2.conj2 GrowthScale.generic_finite_withinBounds).mono fun P hP Z z hDataZ hz hIdeal => ?_
  obtain ⟨Z₀, hZMem8, hc⟩ := hP.1 z hz hDataZ.2.1
  exact S.exists_geometric_base_change.isFlat_pair_of_same_level hP.2 hZMem8 hDataZ hIdeal (hc hIdeal)

private theorem generic_pair_property_of_countable (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.ForGenericSequence fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, Sieve2.DegreeBalance R w w' → S.exists_geometric_base_change.ForwardStep (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.ForGenericSequence fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.AdmissibleLogWidth (z α)) →
      ∃ Z, R.JointBoxLaw Z z ∧ ∀ α γ : Fin m, α ≠ γ → Sieve2.DegreeBalance R (z α) (z γ) →
        S.exists_geometric_base_change.shearInvariant (.fin P) (constantLift P) Z α γ :=
    fun m => forGeneric_forall_countable count m fun Z z hDataZ =>
      GrowthScale.ForGenericSequence.all fun α => GrowthScale.ForGenericSequence.all fun γ =>
      GrowthScale.ForGenericSequence.imp_of_const fun hNonzero => GrowthScale.ForGenericSequence.imp_of_const fun hDegreeBalance => Sieve2.generic_finite_shear_of_balance hn hDataZ hNonzero hDegreeBalance
  refine (((GrowthScale.ForGenericSequence.all hm).conj2 GrowthScale.generic_finite_withinBounds).conj2 GrowthScale.eventually_mem_prime_range).mono fun P hP => ?_
  obtain ⟨⟨hP, hPSub⟩, hRest⟩ := hP
  intro w hw w' hw' hDegreeBalance σ _ _ Z z α γ a hNonzero hDataZ hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have hRel : Sieve2.DegreeBalance R (z α) (z γ) := by rw [hα, hγ]; exact hDegreeBalance
  let e := Fintype.equivFin σ
  have hPowLe30 : R.JointBoxLaw (Z ∘ e.symm) (z ∘ e.symm) := hDataZ.comp e.symm.toEmbedding
  obtain ⟨Z₀, hZMem8, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) hPowLe30.2.1
  have hRelated : Sieve2.DegreeBalance R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact hRel
  have hNe5 : e α ≠ e γ := e.injective.ne hNonzero
  have h1 := S.exists_geometric_base_change.shearInvariant_of_same_level hPSub hZMem8 hPowLe30 hNe5 ⟨_, hRelated.coordinate2 hZMem8 hNe5 hRest⟩ (hs _ _ hNe5 hRelated)
  have h2 := S.exists_geometric_base_change.shearInvariant_comp_equiv (HeightModel.StructuralData.of_joint_box_law hPowLe30) e hNonzero ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact hRel.coordinate2 hDataZ hNonzero hRest⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem curve_point_gives_solution (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.exists_geometric_base_change.Good 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, hGSpec, hGAux⟩ := ((generic_finite_place_of_countable S count).conj2
    ((generic_defect_vanishes_on_sum_pair S count).conj2 (generic_pair_property_of_countable S hn count))).exists_finset_witness
  exact ⟨𝒢, h𝒢, hGSpec, hGAux⟩
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
