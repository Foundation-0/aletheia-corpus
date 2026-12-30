module
public import AbcConjecture.NumberFields.IntegralCoordinates.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

def changeTowers (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    O K (fun _ : ι × Fin d => n) →ₐ[K] O K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) (c q.2 a) * uni p (fun _ : ι × Fin d => n) K (q.1, a))

def ChangeTowersIsobaric : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : Mon (fun _ : ι × Fin d => n)),
    changeTowers p K ι d n c (monomial a 1) ∈ dEq p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (deg p (fun q => ω q.1) a)

def ChangeTowersEval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : Pt p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (changeTowers p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def ChangeTowersBar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    changeTowers p K ι d n c (bar p (fun _ : ι × Fin d => n) K (X q)) =
      bar p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def NullMapOfAlgHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : O K (fun _ : ν => n) →ₐ[K] O K (fun _ : ν => n)) (r : Pt p κ (O K fun _ : ν => n))
    (r' : Pt p κ' (O K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → O K fun _ : ν => n),
    (weightedDegreeLE p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightedDegreeLE p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (weightedDegreeLE p (fun _ : ν => n) K 1 k ⊓ weightedDegreeLE p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weightedDegreeLE p (fun _ : ν => n) K 1 k' ⊓ weightedDegreeLE p (fun _ : ν => n) K τ' (γ' j)) →
    (null₀ p K n k r).map ψ.toLinearMap ≤ null₀ p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def DLeWeightShift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    weightedDegreeLE p (fun _ : ν => n) K 1 k ⊓ weightedDegreeLE p (fun _ : ν => n) K τ γ ≤
      weightedDegreeLE p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def NullZeroOfWittLinear : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : O K (fun _ : ν => n) →ₐ[K] O K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : Pt p (κ × Fin d) (O K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* O K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (null₀ p K n k r).map ψ.toLinearMap ≤ null₀ p K n k r'

def ConjugateRelationsWittLinear : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))),
    ThetaData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (homog (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (changeTowers p (JetTheory.Kb p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (JetTheory.Kb p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (JetTheory.Kb p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) (ρ' (i, b))).coeff j

def NormFormSplits : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))),
    ThetaData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def TransportOfParts : Prop :=
  ChangeTowersIsobaric → ChangeTowersEval → ChangeTowersBar → NullMapOfAlgHom → DLeWeightShift → NullZeroOfWittLinear → ConjugateRelationsWittLinear → NormFormSplits → TransportToConjugates

def HenselWitt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : JetTheory.Kb p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (JetTheory.Kb p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def EmbeddingsOfHensel : Prop := HenselWitt → ExistsConjugateEmbeddings

end AbcNumberFields
