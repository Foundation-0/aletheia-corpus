/- Reading edition
Sets up a growth scale with an ultrafilter, total variation distance, discrete box laws,
approximate equality of integer processes, budgets, a prime density filter and uniform
residue conditions.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

export AuxiliaryTheory.PrimeCoordinates (SampleDomain pairConsistencyIndicator Loc prob Uniform2 Indep rename2)
abbrev finiteRenamingGroup := AuxiliaryTheory.finiteRenamingGroup CoordSlot
noncomputable def totalVariationDistance {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def uniformExpIntervalMeasure (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure GrowthScale where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  hIndexJ : Tendsto J atTop atTop
  n : ℕ

noncomputable def GrowthScale.P₀ (R : GrowthScale) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def GrowthScale.logSquaredScale (R : GrowthScale) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev IntegerProcess := ℕ → SampleDomain → ℤ
abbrev ProjectiveVarieties2 := ℕ → finiteRenamingGroup
abbrev IntegerSequence := ℕ → ℤ

@[simp] theorem smul_process_apply (u : IntegerSequence) (Z : IntegerProcess) (i : ℕ) (ω : SampleDomain) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ProjectiveVarieties2 IntegerProcess where
  smul g Z i := rename2 (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev constantLift (u : ℕ → ℕ) : IntegerSequence := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace GrowthScale
variable (R : GrowthScale)

noncomputable def ultralimitFiltration (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def IsInverseScaleError (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def ApproxEqualProcesses (Z Z' : IntegerProcess) : Prop := R.IsInverseScaleError fun i => pairConsistencyIndicator.real {ω | Z i ω ≠ Z' i ω}
def ApproxEqualJointLaws {σ : Type} [Fintype σ] (Z Z' : σ → IntegerProcess) : Prop :=
  R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α i ω) (pairConsistencyIndicator.map fun ω α => Z' α i ω)
noncomputable def budget (z : ℕ → ℝ) : ℝ := R.ultralimitFiltration fun i => z i / R.J i
def AdmissibleLogWidth (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logSquaredScale i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def JointBoxLaw {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.AdmissibleLogWidth (z α)) ∧
    R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α i ω) (Measure.pi fun α => uniformExpIntervalMeasure (z α i))
def BoxLaw (Z : IntegerProcess) (z : ℕ → ℝ) : Prop := R.JointBoxLaw (fun _ : Unit => Z) fun _ => z
def UniformResidues {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (Q : σ → ℕ → ℕ) : Prop :=
  R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def ExpBounded (u : IntegerSequence) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def ImportedBelow (Y : IntegerProcess) (N : ℕ → ℝ) : Prop := R.IsInverseScaleError fun i => pairConsistencyIndicator.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def joinShiftedUnit (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def exists_rounded_average (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.joinShiftedUnit i).card
theorem tendsto_exception_fraction_univ : Tendsto (R.exists_rounded_average Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.exists_rounded_average Set.univ = fun _ => 0 := by
    funext i
    simp [exists_rounded_average]
  rw [h0]
  exact tendsto_const_nhds
theorem tendsto_exception_fraction_mono {A B : Set (ℕ × ℕ)} (h : Tendsto (R.exists_rounded_average A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.exists_rounded_average B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.exists_rounded_average B i ≤ R.exists_rounded_average A i := by
    intro i
    have hfin : ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.joinShiftedUnit i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold exists_rounded_average
    gcongr
  exact squeeze_zero (fun i => by unfold exists_rounded_average; positivity) hle h
theorem tendsto_exception_fraction_inter {A B : Set (ℕ × ℕ)} (h : Tendsto (R.exists_rounded_average A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.exists_rounded_average B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.exists_rounded_average (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.exists_rounded_average A i + R.exists_rounded_average B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold exists_rounded_average; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.joinShiftedUnit i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold exists_rounded_average
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def primeDensityFilter : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.exists_rounded_average A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendsto_exception_fraction_univ
  sets_of_superset := R.tendsto_exception_fraction_mono
  inter_sets := R.tendsto_exception_fraction_inter
def indexedPrimeFilter : Filter (ℕ × Nat.Primes) := R.primeDensityFilter.comap fun p => (p.1, p.2.1)
def UniformPrimePowerResidues {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) : Prop :=
  (fun p : ℕ × ℕ => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.primeDensityFilter]
    fun p => 1 / R.J p.1

def ApproxIndependent {τ : Type} [Fintype τ] (Z : IntegerProcess) (V : τ → IntegerProcess) : Prop :=
  R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, fun β => V β i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω β => V β i ω))
def CompatibleOrder (Q : ℕ → ℕ) (Z Z' : IntegerProcess) : Prop := R.IsInverseScaleError fun i => pairConsistencyIndicator.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def UniformResiduesBelowDepth {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.ExpBounded (constantLift (Q α))) →
    (∀ α, Q α = 1 ∨ R.budget (fun i => Real.log (Q α i)) < t α) → R.UniformResidues Z Q
def PrimePowerApproximation {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess)
    (E : ∀ p : ℕ × Nat.Primes, σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => prob fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.indexedPrimeFilter]
      fun p => 1 / R.J p.1

def DisjointCoordinateStabilizers {ι : Type} (H : ι → Set ProjectiveVarieties2) : Prop :=
  ∃ (g : ProjectiveVarieties2) (I : ι → ℕ → Finset CoordSlot), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : finiteRenamingGroup).1 ω m = ω m}
end GrowthScale

end AuxiliaryTheory.GrowthScaleModels
