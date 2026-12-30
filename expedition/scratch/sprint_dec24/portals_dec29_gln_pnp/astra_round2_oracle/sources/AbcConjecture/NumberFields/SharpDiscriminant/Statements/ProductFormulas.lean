module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.CalculusExists
public import AbcConjecture.NumberFields.SharpDiscriminant.Statement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField IsDedekindDomain

abbrev FinitePrime₂ (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def ord (w : FinitePrime₂ L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : FinitePrime₂ L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def normalisedOrderAt (w : FinitePrime₂ L) (q : ℕ) (y : L) : ℝ := (ord w y : ℝ) / (ord w (q : L) : ℝ)
def Inert (w : FinitePrime₂ L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def Unr (w : FinitePrime₂ L) (y : L) : Prop := ∀ g, Inert w g → g y = y
end

def evB {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def evP {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evB c x) Θ
def Eqn {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def Rel {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Slow κ m J H ∧ aeval t H = 0

def FormQ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (R : O (JetTheory.Kb p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, Eqn n (aeval x D * y w) (aeval x (b w))) →
    ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ y R
def RatProductFormulaAt (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → Slow k Q J D → (∀ f w, Slow k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → lp M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (R : Option φ → O (JetTheory.Kb p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R f ∈ weightedDegreeLE p _ _ 1 k ∧ FormQ p n D (b f) (bi f) Q₀ (R f)) →
    Rel κ m J fun l => t (.inl l)
def JetProductFormulaOverRat : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, RatProductFormulaAt σ ν ζ φ n k κ m J₀ Q

structure Alg (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  th : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  mz : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zz : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  isCoarse₂ : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (mz f i).Monic
namespace Alg
variable {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def Holds : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (evB c x 𝒜.D) → evP c x Θ 𝒜.W = 0 →
  IsUnit (evP c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, evP c x (evP c x Θ (𝒜.th f i)) (𝒜.mz f i) = 0
def Form (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : O (JetTheory.Kb p) fun _ : σ => n)
    (R : O (JetTheory.Kb p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((evB c x 𝒜.D).coeff 0) → Eqn n (evP c x Θ 𝒜.W) 0 →
    (∀ i, (evB c x 𝒜.D).coeff 0 * Y i = (evP c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, Eqn n (evB c x 𝒜.D * Z i) (evP c x (evP c x Θ (𝒜.th f i)) (𝒜.zz f i))) →
    (evB c x 𝒜.D).coeff 0 * β = (evP c x Θ (𝒜.be f)).coeff 0 →
    ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def pt (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def yv (f : φ) (i : η) : L := evP c (pt t L) ϑ (𝒜.y f i) / evB c (pt t L) 𝒜.D
def bv (f : φ) : L := evP c (pt t L) ϑ (𝒜.be f) / evB c (pt t L) 𝒜.D
def xv (f : φ) (i : ζ) : L := evP c (pt t L) ϑ (𝒜.th f i)
def zv (f : φ) (i : ζ) : L := evP c (pt t L) (𝒜.xv c t ϑ f i) (𝒜.zz f i) / evB c (pt t L) 𝒜.D
end Alg
def AlgebraProductFormula : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (κ₀ k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.mz f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * lp (c g) ≤ J) → 𝒜.Holds c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → evB c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.mz f i).map (evB c t)).Separable) →
      M ≠ 0 → lp M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → FinitePrime₂ L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (evB c (Alg.pt t L))).Splits →
        (∀ f i, ((𝒜.mz f i).map (evB c (Alg.pt t L))).Splits) → evP c (Alg.pt t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.bv c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.yv c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.zv c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.isCoarse₂ (cls q) = false → δ < (q : ℕ) ∧ ∀ i, Unr (w q) (𝒜.xv c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.yv c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.zv c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalisedOrderAt (w q) q (𝒜.bv c t ϑ (cls q)) - 1 - if 𝒜.isCoarse₂ (cls q) then (C * (κ₀ + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.bv c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (R : φ → O (JetTheory.Kb p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R f ∈ weightedDegreeLE p _ _ 1 k ∧
              R f ∈ weightedDegreeLE p _ _ (Sum.elim 0 1) κ₀ ∧ 𝒜.Form c p n f Q₀ (R f)) →
        Rel κ m J fun l => t (.inl l)

structure Model (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  ph : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace Model
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def Holds : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (evB c T 𝓜.dl) →
  evP c T Θ 𝓜.W = 0 → (∀ f, evB c T 𝓜.dl * v f = evP c T Θ (𝓜.el f)) →
  IsUnit (evP c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ evP c T (evP c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.ph 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, evB c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * evB c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * evB c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.ph β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.ph (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evP c (fun i => (t i : L)) ϑ (𝓜.el f) / evB c (fun i => (t i : L)) 𝓜.dl
open Classical in
def eps (t : Fin s → ℚ) (ϑ : L) (w : FinitePrime₂ L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end Model
def FrameInequality : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * lp (c g) ≤ J) → 𝓜.Holds c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evB c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (evB c t)).Separable) →
      E ≠ 0 → Q * lp E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → FinitePrime₂ L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (evB c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (evB c fun i => (t i : L))).Splits) → evP c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, Unr (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalisedOrderAt (w q) q (𝓜.val c t ϑ (𝓜.ph (β q))) - 𝓜.eps c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.ph βi))‖ →
        Rel κ m J t

end AbcNumberFields.SharpDiscriminant.Core
