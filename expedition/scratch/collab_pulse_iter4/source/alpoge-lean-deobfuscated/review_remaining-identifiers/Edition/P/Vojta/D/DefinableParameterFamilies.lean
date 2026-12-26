/- Reading edition
Defines parameter families of complex representations, morphisms between them with
projections, and uniformly bounded Diophantine definability of relations, values and
families, proving stability under pullback.
-/

import P.Arithmetic.C.ComputableDefinabilityFramework
import P.Vojta.C.ComputablyBoundedSizeCalculus

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable

structure AuxiliaryInputs : Prop where
  code : SignedPolynomialCorrectness
  computable2 : PolyFamilyClosure
  enum : REPredClosure
  extend8 : EnumerationClosure
  exElim : DiophantineRelationClosure
  term : DefinableFunctionClosure
  empty : EmptinessSemidecidable
  bounded : V.Vojta.PolynomialBoundProperties

def MutuallyComparable {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def IsBoundedDiophantine {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List SignedPolynomialCode) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ HasAuxiliarySolution E fun i => (v i).elim 0 y

structure GaussianRayAgreement : Type 2 where
  P : Type
  [size : HasSize P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] GaussianRayAgreement.size

structure Hom (Γ' Γ : GaussianRayAgreement) : Type 1 where
  par : Γ'.P → Γ.P
  components2 : ShiftChainCondition par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace GaussianRayAgreement

abbrev base_proof (P : Type) [HasSize P] : GaussianRayAgreement := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : GaussianRayAgreement)

abbrev parameterExtension (J : Γ.P → Type) : GaussianRayAgreement :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev withNat : GaussianRayAgreement := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev adjoinCoordinates (W : Γ.P → Type) : GaussianRayAgreement := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : GaussianRayAgreement := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end GaussianRayAgreement

namespace Hom
variable {Γ Γ' Γ'' : GaussianRayAgreement}

def identity4 (Γ : GaussianRayAgreement) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.components2.comp ρ'.components2,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def sigmaProj (Γ : GaussianRayAgreement) (J : Γ.P → Type) : Hom (Γ.parameterExtension J) Γ :=
  ⟨fun p => p.1, .sigma2 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def natProj (Γ : GaussianRayAgreement) : Hom Γ.withNat Γ := ⟨fun p => p.1, .fst2 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def adjoinProj (Γ : GaussianRayAgreement) (W : Γ.P → Type) : Hom (Γ.adjoinCoordinates W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def extProj (Γ : GaussianRayAgreement) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toSigma2 (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.parameterExtension J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.components2.sigma_mk j, ρ.pt, ρ.var, ρ.rep⟩

def liftWithNat (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : ShiftChainCondition n) : Hom Γ' Γ.withNat :=
  ⟨fun π => (ρ.par π, n π), ρ.components2.pair2 h, ρ.pt, ρ.var, ρ.rep⟩

def parameterExtension (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.parameterExtension fun π => J (ρ.par π)) (Γ.parameterExtension J) :=
  ((sigmaProj Γ' _).trans ρ).toSigma2 fun p => p.2

def withNat (ρ : Hom Γ' Γ) : Hom Γ'.withNat Γ.withNat := ((natProj Γ').trans ρ).liftWithNat (n := fun p => p.2) (.snd .id')

def adjoinCoordinates (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.adjoinCoordinates fun π => W (ρ.par π)) (Γ.adjoinCoordinates W) :=
  ⟨ρ.par, ρ.components2, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : GaussianRayAgreement)

def UniformlyDefinable (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, ShiftChainCondition c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, IsBoundedDiophantine (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def IsDefinableValue (φ : ∀ π, Γ.X π → ℂ) : Prop := UniformlyDefinable (Γ.adjoinCoordinates fun _ => Unit) fun π x => x.2 () = φ π x.1

def IsDefinableFamily (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := IsDefinableValue (Γ.parameterExtension W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : GaussianRayAgreement}

theorem IsBoundedDiophantine.reindex2 {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (e : V → V') :
    IsBoundedDiophantine b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem UniformlyDefinable.pull {R} (h : UniformlyDefinable Γ R) (ρ : Hom Γ' Γ) : UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.components2, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.reindex2 (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem UniformlyDefinable.congr {R S} (h : UniformlyDefinable Γ R) (e : ∀ π x, S π x ↔ R π x) : UniformlyDefinable Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem IsDefinableValue.pull {φ} (h : IsDefinableValue Γ φ) (ρ : Hom Γ' Γ) : IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  UniformlyDefinable.pull h (ρ.adjoinCoordinates _)

theorem IsDefinableValue.congr {φ ψ} (h : IsDefinableValue Γ φ) (e : ∀ π x, ψ π x = φ π x) : IsDefinableValue Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem IsDefinableFamily.pull {W φ} (h : IsDefinableFamily Γ W φ) (ρ : Hom Γ' Γ) :
    IsDefinableFamily Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := IsDefinableValue.pull h (ρ.parameterExtension W)

theorem IsDefinableFamily.pullback4 {W φ} (h : IsDefinableFamily Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := IsDefinableValue.pull h (ρ.toSigma2 j)

theorem IsDefinableFamily.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : IsDefinableFamily Γ W φ :=
  h _ (.sigmaProj Γ W) fun p => p.2

def IsDefinableRelation {P : Type} [HasSize P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  UniformlyDefinable ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) fun π x => R π x.2

end ArithmeticCore.Vojta
