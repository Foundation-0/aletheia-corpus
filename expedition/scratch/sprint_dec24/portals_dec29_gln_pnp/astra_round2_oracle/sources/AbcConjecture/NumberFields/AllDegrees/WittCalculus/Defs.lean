import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section spaces
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → Witt p)

def aLetter : Letter ι V → Submodule (JetTheory.Kb p) (PolynomialsDegreeLT p dep (JetTheory.Kb p) N)
  | .t z T θ => (indGt dep _ (y z) (towerIndicator T) (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype
  | .c ω γ => (weightedDegreeLT p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype

def aWord : LatticeWord (Letter ι V) → Submodule (JetTheory.Kb p) (PolynomialsDegreeLT p dep (JetTheory.Kb p) N)
  | .atom a => aLetter p dep N y a
  | .sup x x' => aWord x ⊓ aWord x'
  | .inf x x' => aWord x ⊔ aWord x'

def relDimA (x x' : LatticeWord (Letter ι V)) : ℝ :=
  ((Module.finrank (JetTheory.Kb p) (aWord p dep N y x') : ℝ) -
    Module.finrank (JetTheory.Kb p) (aWord p dep N y x ⊓ aWord p dep N y x' : Submodule _ _)) /
    Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)

def InWord (w : LatticeWord (Letter ι V)) (Q : O (JetTheory.Kb p) dep) : Prop :=
  ∃ h : Q ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N, (⟨Q, h⟩ : PolynomialsDegreeLT p dep (JetTheory.Kb p) N) ∈ aWord p dep N y w
end spaces

def relPt (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (Witt p)) :
    Pt p κ (O (JetTheory.Kb p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def pointBase (n : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) :
    TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → Witt p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : Witt p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : Witt p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : Witt p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : Witt p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def pointVal (n : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (v : TemplatePoint ι s (bT ι n s k)) : TemplateTower ι κ Unit s → Witt p :=
  Pt.frob (fun l => n - templateDepth ι κ Unit n s l) (pointBase (s := s) (k := k) n z ρ pl v)
end values

section numerators
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def templateNumerator (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def templateExponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end numerators

end AbcNumberFields.DegreeFree.Calc
