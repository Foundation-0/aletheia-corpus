module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.Classes

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial NumberField AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Core

abbrev ClassVariable (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev DescentVariable (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × ClassVariable ζ δ

def slot {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : ClassVariable ζ δ) : σ ⊕ DescentVariable ν ζ φ δ := .inr (.inr (.inr (f, v)))

def old {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ DescentVariable ν ζ φ δ := Sum.map id .inl

def universalClass {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    Cls (MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (old (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (slot (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    th := fun i => (𝒜.th g i).map up, mz := fun i => (𝒜.mz g i).map up, zz := fun i => (𝒜.zz g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def specializedClass {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : Cls ℚ η ζ :=
  { D := evB c t 𝒜.D, W := 𝒜.W.map (evB c t), be := (𝒜.be g).map (evB c t), y := fun j => (𝒜.y g j).map (evB c t),
    th := fun i => (𝒜.th g i).map (evB c t), mz := fun i => (𝒜.mz g i).map (evB c t),
    zz := fun i => (𝒜.zz g i).map (evB c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure PointHypotheses {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.mz f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, lp (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  holds : 𝒜.Holds c ∧ evB c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.mz f i).map (evB c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (evB c (Alg.pt t L))).Splits ∧
    (∀ f i, ((𝒜.mz f i).map (evB c (Alg.pt t L))).Splits) ∧ evP c (Alg.pt t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.bv c t ϑ f ≠ 0

def Sizes : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def PrimeCls : Prop :=
  ∀ δ n : ℕ, ∃ cA : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (κ₀ k M N : ℕ)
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

def PointFin : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ),
    0 < k₂ → IsCertificateDenominator (universalClass 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def PointInf : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : Alg γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ DescentVariable ν ζ φ δ)) ℤ),
    0 < k₂ → IsCertificateDenominator (universalClass 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      PointHypotheses 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.yv c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.zv c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : ClassVariable ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.bv c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ DescentVariable ν ζ φ δ → ℚ, t' ∘ old = t → (∀ v, t' (slot none v) = Y v) →
          evB c t' D' ≠ 0 ∧ ∀ a, |((evB c t' (b a) / evB c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end AbcNumberFields.SharpDiscriminant.Loc
