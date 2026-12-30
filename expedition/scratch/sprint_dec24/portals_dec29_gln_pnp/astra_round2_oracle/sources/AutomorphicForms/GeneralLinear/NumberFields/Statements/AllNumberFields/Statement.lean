import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Corollaries.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.NumberFieldStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.AsaiPolesStatement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Statement

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.ClassicalForms
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

variable (R : Family) (A : ArchFamily)

def Compatible {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (χ : Gal(Ω/K) → ℂ) (γ : Sys K) : Prop :=
  (∀ (p : Nat.Primes) (e : Ω →+* PadicAlgCl p) (g : LG p) σ, (∀ x, e (σ x) = g.1 • e x) → R (e.comp (algebraMap K Ω)) γ g = χ σ) ∧
  ∀ (e : Ω →+* ℂ) (w : RealWeilGroup) σ, (∀ x, e (σ x) = ac w (e x)) → A (e.comp (algebraMap K Ω)) γ w = χ σ

variable (K : Type) [Field K] [NumberField K]
def StrongArtin : Prop := ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d), ∃ (Y : RealIsobaricSum K) (γ : Sys K) (T : Multiset ℝ),
  Has Y γ ∧ Y.rank = d ∧ (∀ v a, Y.HasIsobaricSatakeParameters v a ↔ Fits r v a) ∧
  (∀ (Q : Pl N) (j : ℕ) (C : Finset Gal(N/K)), 0 < j → (∀ σ, σ ∈ C ↔ IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) → C.card * FunctorialLifts₂.ps j (lr γ (Q.under (𝓞 K))) = ∑ σ ∈ C, (r σ).val.trace) ∧
  Compatible R A (fun σ => (r σ).val.trace) γ ∧ HasIsobaricInfinitesimalCharacter₂ γ (fun _ => Multiset.replicate d 0) ∧ Whole γ (∑ _τ : K →+* ℂ, Multiset.replicate d 0) T ∧
  ((IsIrreducible fun σ => Unitary.toUnits (r σ)) → (0 < d → Y.r = 1) ∧ (2 ≤ d → T = 0))
variable {K} in
def Attached (f : Form K) (a : Sys K) {d : ℕ} (r : GaloisGroup K →ₜ* GL (Fin d) ℂ) : Prop := (Set.range r).Finite ∧ IsIrreducible r ∧
  (∀ v x, Sat v f.φ x → HasPolynomial r v (pol x)) ∧ Compatible R A (fun σ => (r σ).val.trace) a
def HasArtin : Prop := ∀ (f : Form K) S a, Par f S a → (∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate f.n 0)) → ∃ r : GaloisGroup K →ₜ* GL (Fin f.n) ℂ, Attached R A f a r
def LeastEigenvalueAtLevel : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ),
  IsMaassCuspFormGammaZero χ l φ → LapAt (MonoidHom.id _) φ ((((n : ℂ) + 1) ^ 3 - (n + 1)) / 24) → l = Multiset.replicate (n + 1) 0 ∧
    ∃ (f : Form ℚ) (β : Sys ℚ) (r : GaloisGroup ℚ →ₜ* GL (Fin (n + 1)) ℂ), (∀ v : Pl ℚ, (N : 𝓞 ℚ) ∉ v.asIdeal → Sat v f.φ (β v)) ∧ Attached R A f β r ∧
      ∀ (p : ℕ) (c : ℕ → ℂ), p.Prime → (∀ j, HeckeEigen χ (p ^ j) φ (c j)) → ∃ v, q v = p ∧ IsInverseEulerSeries c (β v)
variable (E : Type) [Field E] [NumberField E] [Algebra K E]
def LocalInduction : Prop := ∀ δ : Sys E, IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (WhittakerExponentBound.ind E δ : Sys K) ∧
  (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, R t (WhittakerExponentBound.ind E δ) g = ∑ t' : E →+* PadicAlgCl p with t'.comp (algebraMap K E) = t ∧ g ∈ CompletionLanglandsSubgroup t', R t' δ g) ∧
  ∀ (τ : K →+* ℂ) w, A τ (WhittakerExponentBound.ind E δ) w = ∑ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, A τ' δ w
def LocalBaseChange : Prop := ∀ γ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res E γ) ∧
  (∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, R t (res E γ) g = R (t.comp (algebraMap K E)) γ g) ∧
  ∀ (τ : E →+* ℂ) w, (Outer w → ComplexEmbedding.IsReal τ) → A τ (res E γ) w = A (τ.comp (algebraMap K E)) γ w

structure Analytic : Prop where
  systems (K : Type) [Field K] [NumberField K] : LocalRootRules K
  selberg : Main.Laplace
  ramanujan (K : Type) [Field K] [NumberField K] : Main.Everywhere K ∧ Main.SelbergClass ℚ K
  riemann (K : Type) [Field K] [NumberField K] : Standard K ∧ CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K
  transfers (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] : C1 K E ∧ BaseChangeExists K E

structure Parametric : Prop where
  parameters : IsRec R ∧ ArchUnique ∧ ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K)) ∧ Spherical K R ∧
    ∀ R' : Family, IsRec R' → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) γ, IsWeaklyAutomorphic γ → ∀ g ∈ CompletionLanglandsSubgroup t, R' t γ g = R t γ g
  conductor (K : Type) [Field K] [NumberField K] : EpsilonFactors₂.Conductor K R
  localTransfers (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] : LocalInduction R A K E ∧ LocalBaseChange R A K E
  strongArtin (K : Type) [Field K] [NumberField K] : StrongArtin R A K
  quarter : LeastEigenvalueAtLevel R A
  group : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
    (ι : QuaternionForms.WeilReal →ₜ* Z.carrier), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N ι
  covers (K : Type) [Field K] [NumberField K] : (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
    (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
    (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ Link.Corollaries K
  functoriality : Functorial R ∧ FunctorialInf A ∧ ∀ (K : Type) [Field K] [NumberField K], ExactLifts K ∧ LiftsAtInfinity K ∧ LiftsRec K R ∧ ExactLiftsAtFinitePlaces K R
  asai : TensorInf R A ∧ AsaiInf R A ∧ AsaiPoles
  grandRiemann (K : Type) [Field K] [NumberField K] : Grand K ∧ CompletedRiemannHypothesisLifts K
  satoTate (K : Type) [Field K] [NumberField K] : ST.AllRanks K ∧ ST.Exponents K
  artinType (K : Type) [Field K] [NumberField K] : HasArtin R A K

structure Constants : Prop where
  product (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : EpsilonFactors₂.Local K ∧ EpsilonFactors₂.Iwahori K ∧ EpsilonFactors₂.Product K
  exponent (R : Family) (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : IsRec R → EpsilonFactors₂.Equal K R
  claims (K : Type) [Field K] [NumberField K] : ModelCorollaries.Statement.Claims K

def PartialAllNumberFieldsTheorem : Prop := Main.NoPremise ∧ ST.JoinTwo ∧ Analytic ∧ ∃ (R : Family) (A : ArchFamily), Parametric R A
def Result : Prop := PartialAllNumberFieldsTheorem ∧ Constants

end GeneralLinearForms.MainTheorems₃
