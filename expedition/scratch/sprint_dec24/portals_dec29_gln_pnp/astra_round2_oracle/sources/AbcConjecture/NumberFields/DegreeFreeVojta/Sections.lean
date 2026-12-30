import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main
import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement

noncomputable section
namespace AbcNumberFields.Free
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity V
open AbcFoundations.JetTheory (Kb)
open AbcNumberFields.SharpDiscriminant.Core (Model)

def formValue {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (Kb p) S] (β : WittVector p S)
    (R : O (Kb p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (Kb p) _ z R

def HasImplicit {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (Kb p), Satisfies I c →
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

def ProductImplicit (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Etale I → HasImplicit 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.Conclusion I d e δ C
def RationalImplicitOf : Prop := CalcOExists → ProductImplicit (· = 1)
def CoverImplicitOf : Prop := ProductImplicit (· = 1) → ProductImplicit fun _ => True

def ReducedJets : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), ModelHolds 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (Kb p)) (Q : O (Kb p) fun _ : Φ => n), Satisfies I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
      Taylor.IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v → ev (Kb p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
      Taylor.IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v → ev (Kb p) _ v Q = 0

def ModelSections {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (Kb p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → O (Kb p) fun _ : ζ => n), (∀ i f, R i f ∈ weightedDegreeLE p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
      Taylor.IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = formValue (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (Kb p) (fun _ : Fin s => n) T) → q ≠ 0)

def SectionFamily : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  ModelHolds 𝓜 I → ModelComplete 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (Kb p), Satisfies I c → ModelSections 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → O (Kb p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → O (Kb p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (Kb p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weightedDegreeLE p _ _ 1 e ∧ ∀ f, R i f ∈ weightedDegreeLE p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
          Taylor.IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = formValue (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (Kb p) _ T (bar p (fun _ : Fin s => n) _ h) = ∑ i, ev (Kb p) _ T (A i) * q i
def SectionFamilyOf : Prop :=
  ReducedJets → Taylor.Deformation → Taylor.ClearRing → Taylor.AffineElimination → SectionFamily

def HasSections (X : Fibration) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (Kb p),
    ∃ (m : ℕ) (R : Fin m → ψ → O (Kb p) fun _ : ζ => n), (∀ i f, R i f ∈ weightedDegreeLE p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Kb p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (Kb p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = formValue (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (Kb p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def FieldProduct : Prop := ∀ (X : Fibration) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → HasSections X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : Point X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ orderSum (fun f => y.val (β f)) a b → HasRelation e (r * J) fun i => y.val (X.T i)
def ModelWithPoints : Prop := ∀ (X : Fibration) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : Model γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (hv : ∀ f, v f ∈ A),
    ModelHolds 𝓜 (FrameModel.relations c) ∧ ModelComplete 𝓜 (FrameModel.relations c) ∧ Taylor.IsPoint 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), Satisfies (FrameModel.relations c) c' →
      Taylor.IsPoint 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hv f⟩ = v' f
def FieldProductOf : Prop :=
  ModelWithPoints → SectionFamily → Types.LocalSizes → (ProductImplicit fun _ => True) → FieldProduct

end AbcNumberFields.Free
