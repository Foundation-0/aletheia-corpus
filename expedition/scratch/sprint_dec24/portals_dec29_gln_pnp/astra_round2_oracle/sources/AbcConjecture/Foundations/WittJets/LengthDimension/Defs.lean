module

public import AbcConjecture.Foundations.WittJets.LengthDimension.FiniteGradings
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

abbrev PrimeFieldClosure₂ (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section Levels
variable {B : Type} [Fintype B]
abbrev Lv (B : Type) : Type := B → ℝ × ℝ
def gl (j : B → ℕ) (κ : ℝ) : Measure (Lv B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def lin (s t : B → ℝ≥0) (ω : Lv B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def vv (ω : Lv B) (β : B) : ℝ := (ω β).1 + (ω β).2
def chi [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure Par where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace Par
variable (P : Par)
def LevelRegion₂ : Set (Lv B) := {ω | ∀ β, P.A ≤ vv ω β ∧ 0 ≤ (ω β).2}
def LevelRegion : Set (Lv B) := P.LevelRegion₂ ∩ ({ω | ∃ β, P.A + P.Δ ≤ vv ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def levelBox : Set (Lv B) := {ω | ∀ β, P.A ≤ vv ω β ∧ vv ω β < P.A + P.Δ}
def SubquotientRegion : Set (Lv B) := P.levelBox ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : Lv B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def cylinderX₂ (G : Set (B → ℝ)) : Set (Lv B) := P.levelBox ∩ {ω | (fun β => (ω β).2) ∈ G}
def cylinderZ (G : Set (B → ℝ)) : Set (Lv B) := P.levelBox ∩ {ω | P.y ω ∈ G}
structure Ok (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  ε_le : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  Δ_eq : P.Δ = P.ε * P.N
  big : 8 ≤ P.ε * P.Δ
  A_pos : 0 < P.A
  R_ge : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  flatX : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(gl j κ).real (P.cylinderX₂ G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  flatZ : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(gl j κ).real (P.cylinderZ G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (gl j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  s_nonneg : 0 ≤ P.s
  gap : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end Par

def Reg (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def Spx (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := Reg 0 0 N
end Levels

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure Geo (Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)) (j : B → ℕ) (κ : ℝ) where
  C : CellAlg (Lv B) (Ω.Sub Unit)
  law : C.ν = gl j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  Y_zero : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ lin s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, lg (g S) = lg S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  keepV : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (vv ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (vv ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (Lv B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    lg (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev blockDepth₂ (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev pv {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] (T : WittPolynomials.Mon (blockDepth₂ j) →₀ A) (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : A :=
  WittPolynomials.val T ε

namespace Geo
variable {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ} (X : Geo p Ω j κ)
def e : Set (Lv B) → Ω.toPP.defEnd := (exists_cellIdem X.C).choose
def lvl (D : ℕ) (k : B → ℤ) : Set (Lv B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : Par) : Ω.Sub Unit := X.C.cell P.LevelRegion₂
def O (P : Par) : Ω.Sub Unit := X.C.cell P.LevelRegion
def K0 (P : Par) : Ω.Sub Unit := X.C.cell (P.LevelRegion₂ \ P.SubquotientRegion)
def l0 (P : Par) : ℝ := ValLat.rel (X.M P) (X.O P)
def HomPoly (D : ℕ) (F : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → Ω.toPP.defEnd) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : WittPolynomials.Mon (blockDepth₂ j) →₀ Ω.toPP.defEnd,
    (∀ I ∈ co.support, ∀ β, (WittPolynomials.tw p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (lvl (p := p) D k') * F ξ * X.e (lvl (p := p) D k) = pv co ξ
end Geo

structure PolynomialUnitFamily {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ} (X : Geo p Ω j κ) (D c : ℕ) where
  U : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → Ω.toPP.defEndˣ
  zero : U 0 = 1
  poly : X.HomPoly D fun ξ => (U ξ).1
  poly_inv : X.HomPoly D fun ξ => (U ξ)⁻¹.1
  commV : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (vv ⁻¹' F))
  keepX : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  cocycleCellLe : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).mapEnd ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (chi T) 0 a).mapEnd (U (WittPolynomials.auxiliaryPoint p (PrimeFieldClosure₂ p) z)).1 ≤
    X.Y z (chi T) 0 (a - c / (p : ℝ) ^ D)

structure Window (M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)) (j : B → ℕ) (c : ℕ) where
  G : Grd M (B → ℕ)
  U : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → M.toPP.defEndˣ
  zero : U 0 = 1
  co : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd
  co' : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd
  U_eq : ∀ ξ, (U ξ).1 = pv co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = pv co' ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * co' I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.tw p I β
  cocycleProjectionEqZero : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure GAct (N : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)) (j : B → ℕ) where
  G : Grd N (B → ℕ)
  T : WittPolynomials.Mon (blockDepth₂ j) →₀ N.toPP.defEnd
  rep : WittPolynomials.IsRep p (PrimeFieldClosure₂ p) T
  T_gr : ∀ I d, T I * G.π d = G.π (d + WittPolynomials.tw p I) * T I

structure WindowGradedModule {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c : ℕ} (w : Window M j c) (s : ℕ) (η : ℝ) where
  N : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)
  a : GAct N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  leLengthLift : ∀ S, lg S ≤ lg (lift S)
  lengthLiftLe : ∀ S, lg (lift S) ≤ (1 + η) * lg S
  near₁ : ∀ d, a.G.sub {d} ≤ lift (w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  near₂ : ∀ H : Set (B → ℕ),
    lift (w.G.sub H) ≤ a.G.sub {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub {d}).mapEnd (pv a.T ε) ≤
    lift ((w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1)

def dr (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure Mod {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ} (X : Geo p Ω j κ) (P : Par) (D : ℕ) where
  N : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)
  a : GAct N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.K0 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_trace : ∀ S, lift (S ⊓ X.M P ⊔ X.K0 P) = lift S
  lift_top : lift ⊤ = ⊤
  lengthSubLeLengthLift : ∀ S, lg (S ⊓ X.M P) - lg (S ⊓ X.K0 P) ≤ lg (lift S)
  lengthLiftLeSubAdd : ∀ S, lg (lift S) ≤ lg (S ⊓ X.M P) - lg (S ⊓ X.K0 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, dr p j D d β ≤ P.R + P.Δ + 2
  box₁ : ∀ d, a.G.sub {d} ≤ lift (X.C.cell (P.SubquotientRegion ∩ {ω | ∀ β, |P.y ω β - dr p j D d β| ≤ 2}))
  box₂ : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.sub {d | ∃ ω ∈ E ∩ P.SubquotientRegion, ∀ β, |P.y ω β - dr p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - dr p j D d β) →
    (a.G.sub {d}).mapEnd (pv a.T (WittPolynomials.auxiliaryPoint p (PrimeFieldClosure₂ p) z)) ≤ lift (X.Y z (chi T) 0 c)
end Geometry

end AbcFoundations.WittJets.AutomorphicFormDictionary
