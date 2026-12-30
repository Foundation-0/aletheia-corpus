module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.PolynomialBounds
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.PlaceClasses

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcNumberFields.V.Cover
open AbcNumberFields.UniformInequality (lh lD)
open AbcFoundations.JetTheory (Kb)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def formValue {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (Kb p) S] (β : WittVector p S)
    (R : O (Kb p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (Kb p) _ z R

def ImplicitAt {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (Kb p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → O (Kb p) fun _ : σ => n) (R : Fin m → φ → O (Kb p) fun _ : ζ => n)
    (h : MvPolynomial σ (Kb p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R i f ∈ weightedDegreeLE p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (Kb p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalRoot c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalRoot c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalRoot c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = formValue (β f) (R i f) (Z f)) ∧
        ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ h) =
          ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * q i

def ProductPower (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.Etale I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, Satisfies I c → ImplicitAt 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → CoverSize g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ConclusionAt 𝒜 I d e δ C r ρ

def CalcOPower : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → NumberFieldCalculus d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def WidePower : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    lD F ≤ ρ * J → (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (lp (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → lp M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (JetTheory.Kb p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, bar p _ _ (X (u j, i))) ^ g j) s,
        ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def StagesPower : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPoint den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * lp (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (JetTheory.Kb p),
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def MasterPower : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPoint den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ lp (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (JetTheory.Kb p),
      Family p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def InputImplicit : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → Presents 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → CoverSize g 𝒜 → Bounded g den → Bounded g cof →
  (∀ l, Bounded g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (JetTheory.Kb p))
    (c : γ → WittVector p (JetTheory.Kb p)), (∀ g, c' (some g) = c' none * c g) → ImplicitAt 𝒜 p n k e c →
    ∀ (τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (Free.denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, Family p _ n (specialize c' den) (fun l => specialize c' (num l)) Free.coordinate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def EliminationPower : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : Jet K n (Fin s)), Q ≠ 0 → Q ∈ weightedDegreeLE p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mon fun _ : Fin s => n) (A : Fin m → Jet K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightedDegreeLE p _ K 1 e

end Rational

section Covers
open Polynomial

def RootJetsPower : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, InSpan p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → InSpan p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    InSpan p K n x c (WittVector.teichmuller p u) → InSpan p K n x c' θ

def TraceImplicit : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : O K fun _ : ζ => n),
    (∀ i, (weight ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ weightedDegreeLE p _ K 1 k →
    ∑ i, (weight ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ jetSpan p K n x k'

def ImplicitDescends : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.Etale I → IsWeightSum E τ →
    IsBase 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)) (e : ℕ), Satisfies I c →
      ImplicitAt 𝒜 p n k e c → ImplicitAt ℬ p n k' e c
end Covers

def Leaf (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', Step a G G' → P G'

structure PolynomialLeaves : Prop where
  height : Leaf QuotHeight
  special : Leaf SpecializeBoundWith
  residue : Leaf SmallResidueWith
  short : Leaf ShortMultiplesOWith
  algebra : Leaf StagesAlgebraWith
  killable : Leaf FamilyRetractionWith
  merge : Leaf MergeWith
  system : Leaf SystemExistsWith
  weights : Leaf WeightSumWith
  base : Leaf BaseExistsWith
  deform : Leaf DeformationWith
  input : Leaf InputImplicit

def WidePowerOf : Prop := ∀ a G G', Step a G G' → CalcOPower G → WidePower G'
def StagesPowerOf : Prop := ∀ a G G', Step a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → WidePower G →
  StagesAlgebraWith G → ShortMultiplesOWith G → SpecializeBoundWith G → StagesPower a G'
def MasterPowerOf : Prop := ∀ a G G', Step a G G' → FamilyRetractionWith G → SpecializeBoundWith G → StagesPower a G →
  MasterPower a G'
def RationalPowerOf : Prop := ∀ a G G', Step a G G' → MasterPower a G → MergeWith G → SystemExistsWith G →
  InputImplicit G → SpecializeBoundWith G → QuotHeight G → ProductPower a G' (· = 1)
def RootJetsPowerOf : Prop := ∀ a G G', Step a G G' → RootJetsPower a G'
def TraceImplicitOf : Prop := ∀ a G G', Step a G G' → RootJetsPower a G → TraceImplicit a G'
def ImplicitDescendsOf : Prop := ∀ a G G', Step a G G' → TraceImplicit a G → ImplicitDescends a G'
def CoverPowerOf : Prop := ConclusionAtLifts → ∀ a G G', Step a G G' → WeightSumWith G → BaseExistsWith G →
  ImplicitDescends a G → ProductPower a G (· = 1) → ProductPower a G' fun _ => True
def PolyDominatingIterateGrowth : Prop := ∀ a i b Q, (fair a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (fair a)^[i + 1] b

end AbcNumberFields.V.Four
