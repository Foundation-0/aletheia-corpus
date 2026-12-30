import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

section
variable (K : Type) [Field K] [NumberField K]
def IR (γ : Sys ℚ) : Sys ℚ := inductionToRat (res K γ)
end

section
variable {k : Type} [Field k] [NumberField k]
def IsLim (M : (Pl k → ℂ) → ℂ) : Prop := ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ 𝓝[>] 1 ∧ ∀ φ, Bd φ → Tendsto (mean ∅ φ) U (𝓝 (M φ))
structure MeanOverPlacesRules (M : (Pl k → ℂ) → ℂ) : Prop where
  mn : ∀ φ c, Bd φ → HasDirichletMean₂ φ c → M φ = c
  add : ∀ φ ψ, Bd φ → Bd ψ → M (φ + ψ) = M φ + M ψ
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → ℂ) (φ : ι → Pl k → ℂ), (∀ i ∈ s, Bd (φ i)) → M (∑ i ∈ s, a i • φ i) = ∑ i ∈ s, a i * M (φ i)
  star : ∀ φ, Bd φ → M (fun v => conj (φ v)) = conj (M φ)
  ae : ∀ φ ψ, Bd φ → φ =ᶠ[cofinite] ψ → M φ = M ψ
  le : ∀ φ ψ, Bd φ → Bd ψ → (∀ᶠ v in cofinite, (φ v).re ≤ (ψ v).re) → (M φ).re ≤ (M ψ).re
def Orth (η : ℕ → Pl k → ℂ) : Prop := (∃ C : ℝ, ∀ j, ∀ᶠ v in cofinite, ‖η j v‖ ≤ C) ∧ ∀ i, {j | ¬ HasMeanInnerProduct (η i) (η j) 0}.Finite
end

def St_lim : Prop := ∀ (k : Type) [Field k] [NumberField k], (∃ M : (Pl k → ℂ) → ℂ, IsLim M) ∧ (∀ M : (Pl k → ℂ) → ℂ, IsLim M → MeanOverPlacesRules M) ∧
  ∀ (φ : Pl k → ℂ) c, Bd φ → (∀ M, IsLim M → M φ = c) → HasDirichletMean₂ φ c
def St_null : Prop := ∀ (k : Type) [Field k] [NumberField k] (M : (Pl k → ℂ) → ℂ) η φ, MeanOverPlacesRules M → Orth η → Bd φ →
  Tendsto (fun j => M (η j * φ)) atTop (𝓝 0)
def Cone : Prop := ∀ (k : Type) [Field k] [NumberField k] (ι : Type) (I : Finset ι) (x : Pl k → ℂ) (b : ι → Pl k → ℂ) (η : ι → ℕ → Pl k → ℂ) (s : ℕ → Sys k),
  Bd x → (∀ i ∈ I, Bd (b i) ∧ Orth (η i)) → (∀ j, IsWeaklyAutomorphic (s j) ∧ tr (s j) =ᶠ[cofinite] x + ∑ i ∈ I, η i j * b i) → ∃ c, IsWeaklyAutomorphic c ∧ Close x (tr c)
def St_cone : Prop := St_lim → St_null → Cone
structure InductionRestrictionRules (K : Type) [Field K] [NumberField K] : Prop where
  pow : ∀ (v : Pl ℚ) (j : ℕ), ∃ m ≤ Module.finrank ℚ K, (j = 0 → 0 < m) ∧ ∀ γ, ps j (IR K γ v) = (m : ℕ) * ps j (γ v)
  split : ∀ v, Splits K v → ∀ γ, IR K γ v = Module.finrank ℚ K • γ v
  up : ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res K γ)
  down : ∀ α : Sys K, IsWeaklyAutomorphic α → IsWeaklyAutomorphic (inductionToRat α)
  loc : ∀ (S : Finset (Pl ℚ)) (r : ℕ) (c : Fin r → Sys ℚ) γ, (∀ i, IsUnimodularCuspidalOff S (c i)) → (∀ v ∉ S, γ v = ∑ i, c i v) → ∀ v ∉ S, lr (IR K γ) v = IR K γ v
def Irs : Prop := ∀ (K : Type) [Field K] [NumberField K], InductionRestrictionRules K
def InverseRootsImplication : Prop := St_lr → InverseRootsTwistInduction → RationalInductionAndBaseChange → Irs
def Near : Prop := ∀ γ : Sys ℚ, Tm γ → IsPotentiallyAutomorphic γ → ∃ c, IsWeaklyAutomorphic c ∧ Close (tr γ) (tr c)
def St_near : Prop := LocalRootRules ℚ → Cone → Irs → Near
structure Pre (R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop) : Prop where
  level : ∀ (E : Type) [Field E] [NumberField E], Nonempty (Level E (R E))
  slices : ∃ (Λ : Level ℚ (R ℚ)) (X : Nat.Primes → Slices Λ.H), Sliced Λ X
  one : R ℚ SatakeSystemBackground.one
  congr : ∀ (E : Type) [Field E] [NumberField E] α β, R E α → α =ᶠ[cofinite] β → R E β
  sum : ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (c : Fin r → Sys E), (∀ i, R E (c i)) → R E (∑ i, c i)
  twist : ∀ (E : Type) [Field E] [NumberField E] α e, R E α → Chr e → R E (tw α e)
  induce : ∀ (E : Type) [Field E] [NumberField E] α, R E α → R ℚ (inductionToRat α)
  restrict : ∀ (E : Type) [Field E] [NumberField E] γ, R ℚ γ → R E (res E γ)
def St_patch : Prop := St_tr → Cmp → LocalRootRules ℚ → Irs → Near → ∀ R, Pre R → ∀ γ, R ℚ γ → IsPotentiallyAutomorphic γ → IsWeaklyAutomorphic γ
def St_rise : Prop := Cone → Irs → ∀ R, Pre R → (∀ γ, R ℚ γ → IsWeaklyAutomorphic γ) → ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] α, R K α → IsWeaklyAutomorphic α
def St_part : Prop := ∀ R, Pre R → (∀ (K : Type) [Field K] [NumberField K], (∀ α, R K α → IsWeaklyAutomorphic α) → ∀ S c, IsUnimodularCuspidalOff S c →
    Simple (R K) c ∧ ∀ α δ, R K α → IsWeaklyAutomorphic δ → α =ᶠ[cofinite] c + δ → R K c) ∧
  (Irs → (∀ γ, R ℚ γ → IsWeaklyAutomorphic γ) → ∀ (K : Type) [Field K] [NumberField K], (∀ S c, IsUnimodularCuspidalOff S c → R K c) → ∀ S c, IsUnimodularCuspidalOff S c → R ℚ c)

open Automorphic Automorphic.Primes in
def St_rankin : Prop := ∀ (k : Type) [Field k] [NumberField k] S (a b : Sys k), IsUnimodularCuspidalOff S a → IsUnimodularCuspidalOff S b → Mean (fun v => tr a v * conj (tr a v)) 1 ∧
  (Mean (fun v => tr a v * conj (tr b v)) 0 ∨ ∃ t, ∀ v ∉ S, a v = (b v).map (· * osc t v))
def St_geo : Prop := St_rankin → ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ (k : Type) [Field k] [NumberField k], (∀ α : Sys k, LanglandsGroupTheory.Represents Θ α →
    ∃ (S : Finset (Pl k)) (r : ℕ) (c : Fin r → Sys k), (∀ i, IsUnimodularCuspidalOff S (c i) ∧ LanglandsGroupTheory.Represents Θ (c i)) ∧ ∀ v ∉ S, α v = ∑ i, c i v) →
  ∀ n (f : FormsOfAllRanks.Statement.Eigenform n k), (3 ≤ n → FormsAsCovers.Close.Geometry f) → LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f)
def St_pre : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  Pre fun _ _ _ => LanglandsGroupTheory.Represents Θ
def St_known : Prop := St_pre → PotentialOfImaginaryQuadratic

end GeneralLinearForms.Descent
