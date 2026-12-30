module
public import AbcConjecture.NumberFields.Vojta.PlaceClasses.Statement
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet RationalSystemLocalFacts)

def IsPoint {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : Model γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (evalAt c T 𝓜.dl) ∧ evalRoot c T Θ 𝓜.W = 0 ∧ ∀ f, evalAt c T 𝓜.dl * v f = evalRoot c T Θ (𝓜.el f)

def FixedPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : WittJetsTheory.Fil S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WittJetsTheory.ComponentsInFiltration Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (O S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weightedDegreeGE p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (tw p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (uni p _ S)) (N i)).coeff j ∈ weightedDegreeGE p _ S 1 t

def RootLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → Eqn n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ Eqn n θ' θ

def ClearRing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : Jet K n ζ), 0 < n → R ∈ weightedDegreeLE p _ K 1 k → ∃ R' : Jet K n (Option ζ), R' ∈ dEq p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def Deformation : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → Satisfies I c → ∃ ρ : Pt p Φ (O (Jet K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ deg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (Θ' : WittVector p A) (v' : Pt p Φ A),
          IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) Θ' v' ∧ ∀ f, Eqn n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def ClassTaylor : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (JetTheory.Kb p)), Satisfies I c → ∀ (κ : Class Φ B s) (l E k : ℕ) Q R,
    R ∈ weightedDegreeLE p _ _ 1 k → κ.Form 𝓜 l E p n c Q R → ∀ J, deg p 1 J ≤ t →
      ∃ R', R' ∈ weightedDegreeLE p _ _ 1 (k + D' : ℕ) ∧ κ.Form 𝓜 l (E + D') p n c (D p _ J Q) R'

def AffineElimination : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : Jet K n (Fin s)), Q ≠ 0 → Q ∈ weightedDegreeLE p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mon fun _ : Fin s => n) (A : Fin m → Jet K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightedDegreeLE p _ K 1 e

def ClassFamily : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (JetTheory.Kb p), Satisfies I c → ∀ Q₀ : Jet (JetTheory.Kb p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weightedDegreeLE p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → Jet (JetTheory.Kb p) n (Fin s))
      (h : MvPolynomial (Fin s) (JetTheory.Kb p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightedDegreeLE p _ _ 1 e ∧ ∀ (κ : Class Φ B s) (l E : ℕ) R₀, R₀ ∈ weightedDegreeLE p _ _ 1 k → κ.Form 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weightedDegreeLE p _ _ 1 e ∧ Class.Form 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def ClearRingOf : Prop := RationalSystemLocalFacts → ClearRing
def DeformationOf : Prop := FixedPoint → RootLift → Deformation
def ClassTaylorOf : Prop := Deformation → ClearRing → ClassTaylor
def AffineEliminationOf : Prop := ClearRing → AffineElimination
def ClassFamilyOf : Prop := ClassTaylor → AffineElimination → ClassFamily

theorem classFamily_of (tools : RationalSystemLocalFacts) (fixed : FixedPoint) (lift : RootLift) (clear : ClearRingOf)
    (deform : DeformationOf) (taylor : ClassTaylorOf) (eliminate : AffineEliminationOf) (family : ClassFamilyOf) :
    ClassFamily := family (taylor (deform fixed lift) (clear tools)) (eliminate (clear tools))

end AbcNumberFields.V.Taylor
