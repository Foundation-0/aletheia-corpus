module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.Statements
public import AbcConjecture.NumberFields.SharpDiscriminant.BoundedFrames.ProductFormulas

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial NumberField AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Core

def PrimeClsAt (δ n cA : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (κ₀ k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (JetTheory.Kb p) Ω]
    (x : Pt p (σ ⊕ DescentVariable ν ζ φ δ) Ω) (r : Pt p (Fin M) Ω) (Q₀ : O (JetTheory.Kb p) fun _ : σ => n)
    (R : O (JetTheory.Kb p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.mz (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    IsCertificateDenominator (universalClass 𝒜 δ f) (cA * κ₀) (k2 cA κ₀ k) D' N b → 𝒜.Holds c →
    R ∈ weightedDegreeLE p _ _ 1 k → R ∈ weightedDegreeLE p _ _ (Sum.elim 0 1) κ₀ → 𝒜.Form c p n (f.getD 𝒜.inf) Q₀ R →
    (evB c x D').coeff 0 ≠ 0 → (∀ a, evB c x D' ^ N * r a = evB c x (b a)) →
    ∃ R' ∈ weightedDegreeLE p (fun _ : Fin M => n) (JetTheory.Kb p) 1 (2 * k2 cA κ₀ k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (slot f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def SizesAt {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    PointHypotheses 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (specializedClass 𝒜 g c t).Spl (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : FinitePrime₂ L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((specializedClass 𝒜 g c t).D : L)
        Bounded S.Θ w q (padicValNat q V) ∧ (∀ i, Bounded (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, HasOrderAtLeast₂ w q (-(padicValNat q V : ℤ)) (v (specializedClass 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, HasOrderAtLeast₂ w q (-(padicValNat q V : ℤ)) (v ((specializedClass 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, HasOrderAtLeast₂ w q (-(padicValNat q V : ℤ)) (v ((specializedClass 𝒜 g c t).zz i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (specializedClass 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((specializedClass 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (specializedClass 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((specializedClass 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((specializedClass 𝒜 g c t).zz i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (specializedClass 𝒜 g c t).be (S.Θ a₀)

def PointFinAt {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → FinitePrime₂ L),
      PointHypotheses 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.yv c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.zv c t ϑ g i) ≤ 1) ∧
        (𝒜.isCoarse₂ g = false → δ < (q : ℕ) ∧ ∀ i, Unr (w q) (𝒜.xv c t ϑ g i))) →
      ∃ Y : ClassVariable ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, normalisedOrderAt (w q) q (𝒜.bv c t ϑ g) - 1 - aC δ (𝒜.isCoarse₂ g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ DescentVariable ν ζ φ δ → ℚ, t' ∘ old = t → (∀ v, t' (slot (some g) v) = Y v) →
          evB c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (evB c t' (b a) / evB c t' D' ^ N)

def PointInfAt {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      PointHypotheses 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.yv c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.zv c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : ClassVariable ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.bv c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ DescentVariable ν ζ φ δ → ℚ, t' ∘ old = t → (∀ v, t' (slot none v) = Y v) →
          evB c t' D' ≠ 0 ∧ ∀ a, |((evB c t' (b a) / evB c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def SizesWith (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), With.AlgBounded G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → SizesAt 𝒜 δ k g (e G)

def PointFinWith (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ), With.AlgBounded G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsCertificateDenominator (universalClass 𝒜 δ (some g)) k₁ k₂ D' N b → PointFinAt 𝒜 δ k k₁ N g D' b (e G)

def PointInfWith (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ), With.AlgBounded G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsCertificateDenominator (universalClass 𝒜 δ none) k₁ k₂ D' N b → PointInfAt 𝒜 δ k N D' b (e G)

def Cls.Bounded {ι η ζ : Type} (𝒞 : Cls (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (With.Bounded G 𝒞.D ∧ With.Bounded G 𝒞.vp ∧ With.Bounded G 𝒞.β) ∧
    (With.BoundedPoly G 𝒞.W ∧ With.BoundedPoly G 𝒞.be ∧ With.BoundedPoly G 𝒞.e) ∧ (∀ j, With.BoundedPoly G (𝒞.y j)) ∧
    ∀ i, With.BoundedPoly G (𝒞.th i) ∧ With.BoundedPoly G (𝒞.mz i) ∧ With.BoundedPoly G (𝒞.zz i) ∧
      With.BoundedPoly G (𝒞.θ i) ∧ With.BoundedPoly G (𝒞.e' i)

def CertificateWith (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : Cls (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.mz i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.Bounded G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), IsCertificateDenominator 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      With.Bounded (ce G) D' ∧ ∀ a, With.Bounded (ce G) (b a)

end AbcNumberFields.SharpDiscriminant.Loc
