import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale)

def LengthDimensionComparison (X : ExactnessPredicate) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (LatticeWord (Letter ι V) × LatticeWord (Letter ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.All (Letter.IsBoundedAdmissibleLetter k) ∧ q.2.All (Letter.IsBoundedAdmissibleLetter k)) → 0 < η →
    ∃ (s : Scale) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p)
      (ζ : Heights.Comb W n) (σ : ℝ) (E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → JetTheory.Unif (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ relLengthModPrime s ζ E σ ∧ ∀ q ∈ 𝒲,
        |ValLat.rel (evP s ζ E σ y q.1) (evP s ζ E σ y q.2) - relLengthModPrime s ζ E σ * dr p dep (s.N * σ) y q.1 q.2|
          ≤ η * relLengthModPrime s ζ E σ

def TowerLimitExists (X : ExactnessPredicate) : Prop :=
  ∀ (R : Regime) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (TowerLimitStructure dep X R τ)
def TowerLimitOfExactSystems (X : ExactnessPredicate) : Prop := (∀ R : Regime, 0 < R.n → Nonempty (WittJets.Plus X R)) → TowerLimitExists X

def LengthsNearDimensions (X : ExactnessPredicate) : Prop :=
  ∀ (R : Regime) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : TowerLimitStructure dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → IntegerSeq) (𝒲 : List (LatticeWord (Letter ι V) × LatticeWord (Letter ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, Admissible R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.All (Letter.IsBoundedAdmissibleLetter k) ∧ q.2.All (Letter.IsBoundedAdmissibleLetter k)) → 0 < η →
    ∃ s : Scale, ∀ᶠ p in R.mostP, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |ValLat.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * dr (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def LengthsOfLengthDimensionComparison (X : ExactnessPredicate) : Prop := LengthDimensionComparison X → LengthsNearDimensions X

def placeSeq {ι V : Type} (Y : V → ι → IntegerSeq) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def LiouvilleRule (X : ExactnessPredicate) : Prop :=
  ∀ (R : Regime) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : TowerLimitStructure dep X R τ) (s : Scale)
    (k : ℕ) {V : Type} (Y : V → ι → IntegerSeq) (o : V) (small : Set V) (r : Rule ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, Admissible R τ (Y v)) → Y o = 0 → (∀ v ∈ small, RateZero R (Y v)) →
    r.S.All (Letter.IsBoundedAdmissibleLetter k) → (r.K o).All (fun a => a.IsBoundedAdmissibleLetter k ∧ a.IsCutOrAtPointIn small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).IsAdmissiblePlace R ∧
      0 < (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R ∧ 2 * (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).Disj R (.fin (placeSeq Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        ValLat.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g *
        (ValLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def HoldsAt (T : Template) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.RulesAt p N y fun v l => lp (y v l) / J
def HoldsAlongSequences (T : Template) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ lp (M i) ≤ T.k * J i) → ∃ i, HoldsAt T (J i) (y i) (M i)

def HoldsAlongSequencesOf (X : ExactnessPredicate) : Prop := TowerLimitExists X → LengthsNearDimensions X → LiouvilleRule X → ∀ T : Template, T.IsWellFormedTemplate → HoldsAlongSequences T

end AbcNumberFields.G
