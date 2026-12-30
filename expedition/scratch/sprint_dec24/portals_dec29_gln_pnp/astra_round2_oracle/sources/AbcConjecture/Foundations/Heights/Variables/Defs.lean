module

public import AbcConjecture.Foundations.JetTheory.Variables

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

export AbcFoundations.JetTheory (NameSampleSpace UniformNameMeasure Loc pr Unif Indep variableMap₂)
abbrev GG := AbcFoundations.GG Name
noncomputable def tv {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def boxLaw (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure Regime where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  hJ : Tendsto J atTop atTop
  n : ℕ

noncomputable def Regime.P₀ (R : Regime) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def Regime.LogScaleSq (R : Regime) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev IntVariableSeq := ℕ → NameSampleSpace → ℤ
abbrev GroupSeq := ℕ → GG
abbrev IntegerSeq := ℕ → ℤ

@[simp] theorem integerSeq_smul_apply (u : IntegerSeq) (Z : IntVariableSeq) (i : ℕ) (ω : NameSampleSpace) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction GroupSeq IntVariableSeq where
  smul g Z i := variableMap₂ (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev cst (u : ℕ → ℕ) : IntegerSeq := fun i => (u i : ℤ)
instance instFactPrimeValNat_abcConjecture (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance instNeZeroNatHPowValPrime (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace Regime
variable (R : Regime)

noncomputable def lim (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def IsNegligible₂ (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def AlmostEqual (Z Z' : IntVariableSeq) : Prop := R.IsNegligible₂ fun i => UniformNameMeasure.real {ω | Z i ω ≠ Z' i ω}
def SameLaw {σ : Type} [Fintype σ] (Z Z' : σ → IntVariableSeq) : Prop :=
  R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω α => Z α i ω) (UniformNameMeasure.map fun ω α => Z' α i ω)
noncomputable def sz (z : ℕ → ℝ) : ℝ := R.lim fun i => z i / R.J i
def IsSize (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.LogScaleSq i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def Config {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.IsSize (z α)) ∧
    R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => boxLaw (z α i))
def HasSize (Z : IntVariableSeq) (z : ℕ → ℝ) : Prop := R.Config (fun _ : Unit => Z) fun _ => z
def UnifRes {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) (Q : σ → ℕ → ℕ) : Prop :=
  R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def Exp (u : IntegerSeq) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def Below (Y : IntVariableSeq) (N : ℕ → ℝ) : Prop := R.IsNegligible₂ fun i => UniformNameMeasure.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def win (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def share (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.win i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.win i).card
theorem share_univ : Tendsto (R.share Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [share]
theorem share_mono {A B : Set (ℕ × ℕ)} (h : Tendsto (R.share A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.share B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold share; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.win i).finite_toSet.subset fun P hP => hP.1)
theorem share_inter {A B : Set (ℕ × ℕ)} (h : Tendsto (R.share A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.share B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.share (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold share; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.win i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.win i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.win i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold share
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
def most : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.share A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.share_univ
  sets_of_superset := R.share_mono
  inter_sets := R.share_inter
def mostP : Filter (ℕ × Nat.Primes) := R.most.comap fun p => (p.1, p.2.1)
def IndepRes {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) : Prop :=
  (fun p : ℕ × ℕ => tv (UniformNameMeasure.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.most]
    fun p => 1 / R.J p.1

def NearlyIndependent {τ : Type} [Fintype τ] (Z : IntVariableSeq) (V : τ → IntVariableSeq) : Prop :=
  R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map fun ω β => V β i ω))
def Congr (Q : ℕ → ℕ) (Z Z' : IntVariableSeq) : Prop := R.IsNegligible₂ fun i => UniformNameMeasure.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def JointlyUniformResidues {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.Exp (cst (Q α))) →
    (∀ α, Q α = 1 ∨ R.sz (fun i => Real.log (Q α i)) < t α) → R.UnifRes Z Q
def Hat {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq)
    (E : ∀ p : ℕ × Nat.Primes, σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => pr fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.mostP]
      fun p => 1 / R.J p.1

def IndepGroups {ι : Type} (H : ι → Set GroupSeq) : Prop :=
  ∃ (g : GroupSeq) (I : ι → ℕ → Finset Name), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : GG).1 ω m = ω m}
end Regime

end AbcFoundations.Heights
