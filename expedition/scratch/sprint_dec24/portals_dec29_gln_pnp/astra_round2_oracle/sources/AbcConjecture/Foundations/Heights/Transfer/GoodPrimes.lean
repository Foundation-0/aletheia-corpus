module

public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
public import AbcConjecture.Foundations.Heights.LimitSpace.CrossDefect
import AbcConjecture.Foundations.Heights.GoodPrimes.OneConfiguration

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)

private theorem exists_config {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.IsSize (z α)) :
    ∃ Z, R.Config Z z :=
  (Regime.fresh_config (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem generic_lists {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → IntVariableSeq) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.Config Z z → R.Generic (Q m Z z)) : R.Generic fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.IsSize (z α)) → ∃ Z, R.Config Z z ∧ Q m Z z P := by
  refine .all fun m => .ball (Set.countable_pi fun _ => count) fun z _ => .imp fun hz => ?_
  obtain ⟨Z, hZ⟩ := exists_config hz
  exact (h m Z z hZ).mono fun P hP => ⟨Z, hZ, hP⟩

private theorem exists_listed {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → IntVariableSeq) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.IsSize (z α)) → ∃ Z, R.Config Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z} (hZ : R.Config Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → IntVariableSeq), R.Config Z₀ (z ∘ e.symm) ∧ R.Config (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, hZ₀, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZ.2.1 _
  exact ⟨_, e, Z₀, hZ₀, by simpa [Function.comp_def] using hZ₀.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem generic_sClean : R.Generic fun P => S.data.SClean (.fin P) 𝔖 := by
  have items := generic_lists count (Q := fun _ Z _ P => S.data.Clean (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZ => GoodPrimes.generic_clean (.of_config hZ)
  refine (items.and Regime.generic_admissible_prime_place).mono fun P ⟨h, hP⟩ σ _ Z z hZ hz => ?_
  obtain ⟨m, e, Z₀, hZ₀, hZ₁, clean⟩ := exists_listed h hZ hz
  exact S.data.clean_of_config hP hZ₁ hZ (S.data.clean_reindex (.of_config hZ₀) e clean)

private theorem generic_pair : R.Generic fun P => ∀ (Z : Fin 2 → IntVariableSeq) z, R.Config Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.data.Clean (.fin P) (Set.range (S.data.K ![Z 0 + Z 1, Z 0])) := by
  have items : R.Generic fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.IsSize (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.Config Z z ∧ S.data.Clean (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .ball (Set.countable_pi fun _ => count) fun z _ => .imp fun hz => .imp fun gap => ?_
    obtain ⟨Z, hZ⟩ := exists_config hz
    exact (GoodPrimes.generic_clean (LimData.fam_pair hZ gap)).mono fun P hP => ⟨Z, hZ, hP⟩
  refine (items.and Regime.generic_admissible_prime_place).mono fun P ⟨h, hP⟩ Z z hZ hz gap => ?_
  obtain ⟨Z₀, hZ₀, clean⟩ := h z hz hZ.2.1 gap
  exact S.data.clean_pair_of_config hP hZ₀ hZ gap clean

private theorem generic_step (hn : 0 < R.n) : R.Generic fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    GoodPrimes.Gap R w w' → S.data.Step (.fin P) 𝔖 w w' := by
  have items := generic_lists count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → GoodPrimes.Gap R (z α) (z γ) →
      S.data.StepAt (.fin P) (cst P) Z α γ)
    fun _ _ _ hZ => .all fun _ => .all fun _ => .imp fun hne => .imp fun gap => GoodPrimes.generic_stepAt hn hZ hne gap
  refine (items.and Regime.generic_eventually_mem_window).mono fun P ⟨h, win⟩ w hw w' hw' gap σ _ _ Z z α γ a hne hZ hα hγ rest ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact rest δ h₁ h₂
  obtain ⟨m, e, Z₀, hZ₀, hZ₁, step⟩ := exists_listed h hZ hz
  have size := Exists.intro _ (gap.hasSize hZ₁ hne win)
  exact S.data.stepAt_of_config (Regime.admissible_of_eventually_mem_window win) hZ₁ hZ hne size (S.data.stepAt_reindex (.of_config hZ₀) e hne
    size (step _ _ (e.injective.ne hne) (by simpa using gap))) a ha

omit count in
theorem good (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.win i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.most ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.data.Good 𝔖 P := fun _ count =>
  ((S.generic_sClean count).and ((S.generic_pair count).and (S.generic_step count hn))).exists_good
end Setup

end AbcFoundations.Heights
