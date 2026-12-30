import AbcConjecture.NumberFields.Effective.Correspondence.ExplicitBound
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations.JetTheory (Kb ResData)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def LiesOver (D : ℕ) (x : Var dep → Witt p) (y : ι → Witt p) : Prop :=
  ∀ β : Var dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def IsFat (π : ∀ N : ℝ, O (Kb p) dep →ₗ[Kb p] TruncatedDistribution p dep (Kb p) N) (e : O (Kb p) dep) (y : ι → Witt p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((blockDegreeLE p dep (Kb p) (towerIndicator T) θ).map (LinearMap.mulLeft (Kb p) e)).map (π N) =
      ann p dep (Kb p) N (indGt dep (Kb p) y (towerIndicator T) θ)

def IsTranslation {A : Type} [Ring A] [Algebra (Kb p) A] (D : ℕ) (t : Mon (WittPolynomials.blockOrder dep) →₀ A)
    (ϱ : O (Kb p) dep →ₐ[Kb p] A) (e : O (Kb p) dep) (x : Var dep → Witt p) : Prop :=
  ∃ J ∈ piece p (Kb p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ piece p (Kb p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def CharactersExist : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → Witt p) → O (Kb p) dep, Dist p dep (Kb p) π e ∧ (∀ y, IsFat π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (Kb p) A] (D : ℕ) (t : Mon (WittPolynomials.blockOrder dep) →₀ A), IsRep p (Kb p) t →
      (∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) →
      ∃ ϱ ν, Lift p (Kb p) D t e ϱ ν ∧ ∀ x y, LiesOver D x y → IsTranslation D t ϱ (χ y) x

def ModuleMoves : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : Geo p Ω j κ) (P : Par), P.Ok j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : PolynomialUnitFamily X D c,
    ∃ m : Mod X P D, ∀ (x : B → Witt p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (chi T) 0 a).mapEnd (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AutomorphicFormDictionary.dr p j D d β) → (m.a.G.sub {d}).mapEnd (pv m.a.T x) ≤ m.lift (Y a)

section Situation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : BlockActionData dep)
structure IsMovedStep (y : ι → Witt S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FiniteLengthSystem.lg (S.X.M S.P ⊓ Y a ⊔ S.X.O S.P) = FiniteLengthSystem.lg (S.X.M S.P ⊓ S.X.Y 0 (chi (above dep T)) 0 a ⊔ S.X.O S.P)
  move : ∃ (x : Var dep → Witt S.p) (e : O (Kb S.p) dep), IsFat S.h.π e y ∧ IsTranslation S.dd S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ above dep T, (S.P.A + S.P.Δ - 3 - AutomorphicFormDictionary.dr S.p (blockOrder₂ dep) S.dd d β) →
      (S.m.a.G.sub {d}).mapEnd (pv S.m.a.T x) ≤ S.m.lift (Y a)
def IsPair (Z : S.Ω.Sub Unit) (b : Submodule (Kb S.p) (TruncatedDistribution S.p dep (Kb S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (above dep T).Nonempty ∧ IsMovedStep S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P ∧
    b = ann S.p dep (Kb S.p) S.P.N (indGt dep (Kb S.p) y (towerIndicator T) θ)) ∨ S.Pair Z b
end Situation

def MovedLetter : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  UniformAtConstants dep (letterTConst (nb dep) C₀) 1 fun S C => ∀ t, S.Gen t C₀ → ∀ y T Y θ, (above dep T).Nonempty → IsMovedStep S y T Y →
    ValLat.d1 (S.circ t (S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P))
      (S.mt t (ann S.p dep (Kb S.p) S.P.N (indGt dep (Kb S.p) y (towerIndicator T) θ))) ≤ C * S.P.ε * S.X.l0 S.P

def SituationLaw : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  UniformAtConstants dep (dictionaryConst (nb dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeWord α),
    (x.All fun a => IsPair S (Z a) (b a)) → (y.All fun a => IsPair S (Z a) (b a)) →
    |ValLat.rel (x.eval Z) (y.eval Z) - S.X.l0 S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (Kb S.p) (TruncatedDistribution S.p dep (Kb S.p) S.P.N))| ≤ C * (wordSize₂ x + wordSize₂ y) * S.P.ε * S.X.l0 S.P

def FrameLengths : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) (Z' : A' → NameSampleSpace → ZMod (p ^ n))
  (w' : G.BlockVariableName dep → A' → Witt p) (x : LatticeWord (G.Atom dep (ι → Witt p))), Continued ζ ξ κ l → Unif (fun ω α => Z α ω) →
    IsFrame (Matrix.of w) → Unif (fun ω α => Z' α ω) → IsFrame (Matrix.of w') →
    ValLat.val (x.eval (atomValue ξ Z w σ)) = ValLat.val (x.eval (atomValue ξ Z' w' σ))

def BlockOperators : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (s : Finset (ι → Witt p)), p ≠ 2 → (∀ i, dep i ≤ n) → Continued ζ ξ κ l → Unif (fun ω α => E α ω) →
    ∃ (d : Dat ζ κ (blockOrder₂ dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : PolynomialUnitFamily d.geo D c, ∀ y ∈ s, ∀ x, LiesOver D x y →
      ∀ (T : Finset (Var dep)) (a : ℝ), (d.geo.Y 0 (chi T) 0 a).mapEnd (u.U x).1 ≤
        atomValue ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), chi T, 0, a - c / (p : ℝ) ^ D⟩

def MovedLetterOf : Prop := ExplicitCircleLengthBound → LayerS → CntLeS → MovedLetter
def SituationLawOf : Prop := GenS → MovedLetter → LetterTExplicit → LetterCExplicit → ExplicitCircleLengthBound → TotalS → SituationLaw
def DictionaryWithIntegerConstants : Prop := CharactersExist → ModuleMoves → FrameLengths → BlockOperators → SituationLaw →
  WittPointDictionaryWithBound dictionaryUniformBound

end AbcNumberFields.DegreeFree
