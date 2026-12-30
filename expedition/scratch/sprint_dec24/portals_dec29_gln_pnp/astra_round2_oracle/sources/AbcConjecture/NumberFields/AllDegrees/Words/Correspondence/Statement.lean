import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Defs
import AbcConjecture.NumberFields.LiouvilleRule.LengthDimensionComparison

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

def NumericGlue : Prop := CoreAt → WittPointDictionaryWithBound E.EffectiveCorrespondence.dictionaryUniformBound

def FrameReduce : Prop := FrameLengths → CoreAtUnit → CoreAt

def ZeroAtoms : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)),
  Continued ζ ξ κ l → Unif (fun ω α => E α ω) → ∀ (σ : ℝ) (s : Scale),
    (G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.M dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) ∧
    (G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.O dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) ∧
    baseLength ξ E (unitFrame dep p) σ s = G.relLengthModPrime s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.Scale.S dep s (V := ι → Witt p) (.c ω γ)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.atP ζ E σ)

def MovedValue : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (d : Dat ζ κ (blockOrder₂ dep) E) (P : Par) (s : Scale) (σ : ℝ), Continued ζ ξ κ l → Nonempty (G.Blk dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → Witt p) (T : Finset ι) (θ : ℝ),
    (G.Scale.S dep s (.t z T θ)).eval (atomValue ξ E (unitFrame dep p) σ) =
      d.geo.M P ⊓ pointSteps ξ E z T ((above dep T).card * P.A - θ * P.N) ⊔ d.geo.O P

def HeadOfCharacters : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : Geo p Ω (blockOrder₂ dep) κ) (P : Par) (D : ℕ) (m : Mod X P D), CharactersExist →
  P.Ok (blockOrder₂ dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : Head p (dep := dep) m.a.T D P.N) (χ : (ι → Witt p) → O (Kb p) dep),
    (∀ y, IsFat h.π (χ y) y) ∧ ∀ x y, LiesOver D x y → IsTranslation D m.a.T h.ϱ (χ y) x

def ModuleOfBlocks : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (P : Par) (s : Finset (ι → Witt p)), ModuleMoves → BlockOperators → p ≠ 2 → (∀ i, dep i ≤ n) →
  Continued ζ ξ κ l → Unif (fun ω α => E α ω) → P.Ok (blockOrder₂ dep) κ →
  ∃ (d : Dat ζ κ (blockOrder₂ dep) E) (D : ℕ) (m : Mod d.geo P D), ∀ y ∈ s, ∀ x, LiesOver D x y → ∀ T : Finset ι,
    (above dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ above dep T, (P.A + P.Δ - 3 - AutomorphicFormDictionary.dr p (blockOrder₂ dep) D d' β) →
      (m.a.G.sub {d'}).mapEnd (pv m.a.T x) ≤
        m.lift (pointSteps ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def MovedLength : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (d : Dat ζ κ (blockOrder₂ dep) E) (P : Par), FrameLengths → Continued ζ ξ κ l → P.Ok (blockOrder₂ dep) κ →
  ∀ (z : ι → Witt p) (T : Finset ι) (a : ℝ), (above dep T).Nonempty →
    FiniteLengthSystem.lg (d.geo.M P ⊓ pointSteps ξ E z T a ⊔ d.geo.O P) =
      FiniteLengthSystem.lg (d.geo.M P ⊓ d.geo.Y 0 (chi (above dep T)) 0 a ⊔ d.geo.O P)

def PreimageExists : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → Witt p), ∃ x : Var dep → Witt p, LiesOver D x y

def SituationsExist : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (P : Par) (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → Witt p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → Continued ζ ξ κ l → Unif (fun ω α => E α ω) →
  ∃ (d : Dat ζ κ (blockOrder₂ dep) E) (D : ℕ) (m : Mod d.geo P D) (h : Head p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (above dep T).Nonempty →
      IsMovedStep (G.situationAtPrime d ok hcut h) y T (pointSteps ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def SituationsExistOf : Prop := CharactersExist → ModuleMoves → FrameLengths → BlockOperators → HeadOfCharacters →
  ModuleOfBlocks → MovedLength → PreimageExists → SituationsExist

def LetterPairs : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (d : Dat ζ κ (blockOrder₂ dep) E) (P : Par) (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : Mod d.geo P D)
  (h : Head p (dep := dep) m.a.T D P.N) (s : Scale) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → Witt p) (a : Letter ι V),
  ZeroAtoms → MovedValue → Continued ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.IsBoundedAdmissibleLetter k →
  (∀ v T θ, a = .t v T θ → (above dep T).Nonempty → IsMovedStep (G.situationAtPrime d ok hcut h) (y v) T
      (pointSteps ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  IsPair (G.situationAtPrime d ok hcut h)
    ((G.Scale.S dep s (G.mapPt (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (atomValue ξ E (unitFrame dep p) σ)) (mirror p dep P.N y a)

def UnitFrameCoreReduction : Prop := SituationsExist → ZeroAtoms → MovedValue → LetterPairs → SituationLaw → CoreAtUnit

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
