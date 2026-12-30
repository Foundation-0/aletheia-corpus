module
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity AbcNumberFields.V.Cover AbcNumberFields.V.Types AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet RationalSystemLocalFacts)
open AbcNumberFields.SharpDiscriminant.Forms (FrameAlg)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def RootJetsWith : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, InSpan p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → InSpan p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    InSpan p K n x c (WittVector.teichmuller p u) → InSpan p K n x c' θ

def TraceFormWith : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : O K fun _ : ζ => n) (y : Ω),
    (∀ i, (weight ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weightedDegreeLE p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, weight ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ jetSpan p K n x k'

def WeightSumWith : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded (G (N + E)) τ ∧ IsWeightSum E τ

def BaseExistsWith : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → CoverSize g 𝒜 → Bounded g τ →
    ∃ ℬ, CoverSize (G g) ℬ ∧ IsBase 𝒜 M τ ℬ

def FormDescendsWith : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.Etale I → IsWeightSum E τ → IsBase 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (JetTheory.Kb p)) f Q₀, Satisfies I c → FibreForm 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k', ℬ.Form p n c f Q₀ R'

def ConclusionAtLifts : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Etale I → IsWeightSum E τ → IsBase 𝒜 M τ ℬ →
    ConclusionAt ℬ I d e δ C r ρ → ConclusionAt 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def DeformationWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → Satisfies I c → ∃ ρ : Pt p Φ (O (Jet K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ deg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (Θ' : WittVector p A) (v' : Pt p Φ A),
          IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) Θ' v' ∧ ∀ f, Eqn n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def ClassTaylorWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (JetTheory.Kb p)), Satisfies I c → ∀ (κ : Class Φ B s) (l E k : ℕ) Q R,
    R ∈ weightedDegreeLE p _ _ 1 k → κ.Form 𝓜 l E p n c Q R → ∀ J, deg p 1 J ≤ t →
      ∃ R', R' ∈ weightedDegreeLE p _ _ 1 (k + D' : ℕ) ∧ κ.Form 𝓜 l (E + D') p n c (D p _ J Q) R'

def AffineEliminationWith : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : Jet K n (Fin s)), Q ≠ 0 → Q ∈ weightedDegreeLE p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mon fun _ : Fin s => n) (A : Fin m → Jet K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightedDegreeLE p _ K 1 e

def ClassFamilyWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (JetTheory.Kb p), Satisfies I c → ∀ Q₀ : Jet (JetTheory.Kb p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weightedDegreeLE p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → Jet (JetTheory.Kb p) n (Fin s))
      (h : MvPolynomial (Fin s) (JetTheory.Kb p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightedDegreeLE p _ _ 1 e ∧ ∀ (κ : Class Φ B s) (l E : ℕ) R₀, R₀ ∈ weightedDegreeLE p _ _ 1 k → κ.Form 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weightedDegreeLE p _ _ 1 e ∧ Class.Form 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def UniversalAlgebraWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (g₀ : ℕ), ModelBounded g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), ModelHolds 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), Satisfies I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : FrameAlg Λ 𝒜 s g ρ Φ B), IsUniversal 𝓜 c M

def ClassSize (g : ℕ) {Φ B : Type} {s : ℕ} (κ : Class Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def ClassCoverWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → Class Φ B s) (l D g : ℕ), ModelBounded g 𝓜 → l + D + card φ ≤ g →
  (∀ f, ClassSize g (κ f)) → ∃ 𝒜 : Cover γ (Fin s ⊕ Bool) (Tower Φ s) φ, CoverSize (G g) 𝒜 ∧
    (∀ I, ModelHolds 𝓜 I → 𝒜.Etale I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p)) (f : φ) Q R,
      (κ f).Form 𝓜 l D p n c Q R → 𝒜.Form p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      evalAt c x 𝒜.D ≠ 0 ∧ evalRoot c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalRoot c x ϑ (𝒜.z f i) / evalAt c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, evalRoot c x ϑ (𝒜.β f) / evalAt c x 𝒜.D = (κ f).gain 𝓜 l D v u

def ClassCount : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : Class Φ B s | ClassSize g κ}.Finite ∧ {κ : Class Φ B s | ClassSize g κ}.ncard ≤ G g

def ModelFormsWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (g : ℕ),
  0 < s → ModelBounded g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), ModelHolds 𝓜 I →
      HasClassForms 𝓜 I {κ | κ.Admissible l c W A} l D n k (max k A)

def ClassFormulaWith : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (Class Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, ClassSize g' κ) → HasClassForms 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → Class Φ B s) (b : FinitePlace F → Class Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 →
          (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b → HasRelation e (r * J) t

def RootJetsWithOf : Prop := ∀ G G', Jump 1 G G' → RootJetsWith G'
def TraceFormWithOf : Prop := ∀ G G', Lift G G' → RootJetsWith G → TraceFormWith G'
def WeightSumWithOf : Prop := ∀ G G', Jump 1 G G' → WeightSumWith G'
def BaseExistsWithOf : Prop := ∀ G G', Lift G G' → BaseExistsWith G'
def FormDescendsWithOf : Prop := GenericPoint → ∀ G G', Lift G G' → TraceFormWith G → FormDescendsWith G'
def CoverWithOf : Prop := ConclusionAtLifts → ∀ G G', Lift G G' → WeightSumWith G → BaseExistsWith G →
  FormDescendsWith G → ProductFormulaWith G (· = 1) → ProductFormulaWith G' fun _ => True
def DeformationWithOf : Prop := FixedPoint → RootLift → ∀ G G', Lift G G' → DeformationWith G'
def ClassTaylorWithOf : Prop := ClearRing → ∀ G G', Lift G G' → DeformationWith G → ClassTaylorWith G'
def AffineEliminationWithOf : Prop := ClearRing → ∀ G G', Jump 1 G G' → AffineEliminationWith G'
def ClassFamilyWithOf : Prop := ∀ G G', Lift G G' → ClassTaylorWith G → AffineEliminationWith G → ClassFamilyWith G'
def UniversalAlgebraWithOf : Prop := ∀ G G', Lift G G' → UniversalAlgebraWith G'
def ClassCoverWithOf : Prop := ∀ G G', Lift G G' → ClassCoverWith G'
def ClassCountOf : Prop := ∀ G G', Lift G G' → ClassCount G'
def ModelFormsWithOf : Prop := FormOfLocal → (∀ (p : ℕ) [Fact p.Prime], SharpDiscriminant.Forms.LocalForms p (JetTheory.Kb p)) →
  ∀ G G', Lift G G' → UniversalAlgebraWith G → ModelFormsWith G'
def ClassFormulaWithOf : Prop := ∀ G G', Lift G G' → ClassFamilyWith G → ClassCoverWith G → ClassCount G →
  (ProductFormulaWith G fun _ => True) → ClassFormulaWith G'
def ModelFrameBoundOfClassesWith : Prop := ClassChoice → ∀ G G', Lift G G' → ModelFormsWith G → ClassFormulaWith G →
  ModelFrameBoundWith G'

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
