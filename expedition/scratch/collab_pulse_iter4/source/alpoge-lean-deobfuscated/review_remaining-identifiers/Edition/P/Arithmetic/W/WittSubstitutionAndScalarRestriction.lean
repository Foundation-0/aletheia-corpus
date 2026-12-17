/- Reading edition
Defines a linear Witt substitution on Witt coordinate polynomials and states its weight,
evaluation and Frobenius compatibility, monotonicity of null spaces, restriction of
scalars relations, norm factorization and Hensel lifting.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddings

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def wittLinearSubstitution (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    CoordPolynomial K (fun _ : ι × Fin d => n) →ₐ[K] CoordPolynomial K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) * wittVariables p (fun _ : ι × Fin d => n) K (q.1, a))

def SubstPreservesWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : WittMultiIndex (fun _ : ι × Fin d => n)),
    wittLinearSubstitution p K ι d n c (monomial a 1) ∈ exactWeight p (fun _ : ι × Fin d => n) K (fun q =>
        ω q.1) (indexWeight p (fun q => ω q.1) a)

def EvalCompSubst : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : CoordinateFamily p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittLinearSubstitution p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def SubstFrobeniusLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittLinearSubstitution p K ι d n c (wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K (X q)) =
      wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def NullSpaceMonotone : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν =>
        n)) (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ν => n))
    (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ →
        φ → CoordPolynomial K fun _ : ν => n),
    (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightAtMost p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ν => n) K 1 k' ⊓ weightAtMost p (fun _ : ν => n) K τ' (γ' j)) →
    (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def WeightSpaceShift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ γ ≤
      weightAtMost p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def RelationSpaceMonotone : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k r'

def RestrictedScalarsRelations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
    IntegralGeneratorData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' (i, b))).coeff j

def NormFormFactorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
    IntegralGeneratorData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def WittLemmasImplyTransfer : Prop :=
  SubstPreservesWeight → EvalCompSubst → SubstFrobeniusLift → NullSpaceMonotone → WeightSpaceShift →
      RelationSpaceMonotone → RestrictedScalarsRelations → NormFormFactorization → IntegerVanishingTransfers

def HenselWittLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : PrimeCoordinates.PrimeFieldClosure p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (PrimeCoordinates.PrimeFieldClosure p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def HenselImpliesWittEmbeddings : Prop := HenselWittLift → WittEmbeddingsOfNorm

end ArithmeticCore
