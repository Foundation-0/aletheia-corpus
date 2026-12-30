module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.GaloisFibre
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.WittVectors

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial NumberField AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Core

structure Cls (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  th : ζ → B[X]
  mz : ζ → B[X]
  zz : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure Cls.Spl {B η ζ : Type} [CommRing B] (𝒞 : Cls B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  spl : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.mz i).map χ = ∏ σ, (X - C (ρ i σ))
  th : ∀ i a, (𝒞.th i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : Cls B η ζ} {χ : B →+* R} (S : 𝒞.Spl χ A E)

def Cls.Spl.Fits (T : Tab R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.th i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.zz i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.ep a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def Cls.Spl.Gen (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def IsCertificateDenominator {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : Cls B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.mz i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.Spl χ A E),
      (S.Gen k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : Tab R η ζ A E) (r : Fin M → R), S.Fits T ∧ T.TableEntryRelations k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.forms)

def Cert : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : Cls B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.mz i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), IsCertificateDenominator 𝒞 k₁ k₂ D' N b

def Cls.fill {B η ζ : Type} [CommRing B] (𝒞 : Cls B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : Cls B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def Cls.Spl.fill {B η ζ : Type} [CommRing B] {𝒞 : Cls B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.Spl χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.fill θ e' e vp β).Spl χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, spl := S.spl, th := S.th }

def Small {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def aC (δ : ℕ) (crude : Bool) : ℕ := if crude then δ * (δ + 1) ^ 4 else 0

def FinitePlaceRationalChoice : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : Cls ℚ η ζ)
    (S : 𝒞.Spl (algebraMap ℚ L) A E) (a₀ : A) (crude : Bool) (Ps : Finset ℕ) (w : ℕ → FinitePrime₂ L) (Bq : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded S.Θ (w q) q (Bq q) ∧ (∀ i, Bounded (S.ρ i) (w q) q (Bq q)) ∧
      (∀ a, HasOrderAtLeast₂ (w q) q (-Bq q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, HasOrderAtLeast₂ (w q) q (-Bq q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, HasOrderAtLeast₂ (w q) q (-Bq q) (v (𝒞.zz i) (S.ρ i σ))) ∧
      (∀ j, HasOrderAtLeast₂ (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, HasOrderAtLeast₂ (w q) q 0 (v (𝒞.zz i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ Bq q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (crude = false → δ < q ∧ ∀ i, Unr (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, Small δ (cN * (1 + ∑ q ∈ Ps, (Bq q + 1) * Real.log q)) θ e' e vp β ∧
      (S.fill θ e' e vp β).Gen k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.fill θ e' e vp β).Fits T → T.TableEntryRelations k₁ k₂ → ∀ t ∈ T.forms, HasOrderAtLeast₂ (w q) q 0 t) ∧
        normalisedOrderAt (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - aC δ crude * (k₁ + 1) ≤ padicValRat q β

def ComplexPlaceRationalChoice : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : Cls ℚ η ζ)
    (S : 𝒞.Spl (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.zz i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.zz i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, Small δ (cN * (B + 1)) θ e' e vp β ∧ (S.fill θ e' e vp β).Gen k₂ ∧
      (∀ T, (S.fill θ e' e vp β).Fits T → T.TableEntryRelations k₁ k₂ → ∀ t ∈ T.forms, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def IntVal : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, lp (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      evP c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * evP c (fun l => (t l : L)) x a) ∧
        house (V * evP c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def NormBd : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def IntegralOrder : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → HasOrderAtLeast₂ w q (-(padicValNat q V : ℤ)) x

def LogSum : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def SlowSpec : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * lp (c g) ≤ J) → Slow k Q J (evB c MvPolynomial.X F)

end AbcNumberFields.SharpDiscriminant.Loc
