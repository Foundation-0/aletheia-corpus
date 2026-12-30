module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def blockOrder (dep : ι → ℕ) : Var dep → ℕ := fun β => β.1.2 + 1

def generatorDegree₂ (ω : ι → ℝ) (a : Mon dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def hgt (a : Mon dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def blockDegreeLE (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | generatorDegree₂ p ω a ≤ γ}
def blockDegreeLT (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | generatorDegree₂ p ω a < γ}
def blockDegreeGE (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | γ ≤ generatorDegree₂ p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : Mon dep →₀ E) (ε : Pt p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure IsRep (t : Mon dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : Pt p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def piece (t : Mon dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (tw p I) ∧ x = t I}

variable (p K) in
def cellGr (D : ℕ) (t : Mon (blockOrder dep) →₀ E) (s : Mon dep) : Submodule K E :=
  piece p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure Dist [Fintype ι] (π : ∀ N : ℝ, O K dep →ₗ[K] TruncatedDistribution p dep K N) (e : (ι → ℤ) → O K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = blockDegreeGE p dep K 1 N
  e_zero : ∀ z, constantCoeff (e z) = 1
  fat : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((blockDegreeLE p dep K (towerIndicator T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      ann p dep K N (indGt dep K (auxiliaryPoint p K z) (towerIndicator T) θ)
  far : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (blockDegreeGE p dep K τ γ).map (π N) = ann p dep K N (weightedDegreeLT p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : Mon (blockOrder dep) →₀ E) (e : (ι → ℤ) → O K dep)
    (ϱ : O K dep →ₐ[K] E) (ν : Var dep → E) : Prop where
  nu_mem : ∀ β, ν β ∈ cellGr p K D t (Finsupp.single β 1)
  lead : ∀ a : Mon dep, ∀ L : List (Var dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : Mon dep | (∀ l, generatorDegree₂ p (towerIndicator {l}) s = generatorDegree₂ p (towerIndicator {l}) a) ∧ hgt p a < hgt p s}, cellGr p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ piece p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (auxiliaryPoint p K fun β : Var dep => z β.1.1) * J ∈
      piece p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : Var dep, ∃ J ∈ piece p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (auxiliaryPoint p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end AbcFoundations.WittJets.WittPolynomials
