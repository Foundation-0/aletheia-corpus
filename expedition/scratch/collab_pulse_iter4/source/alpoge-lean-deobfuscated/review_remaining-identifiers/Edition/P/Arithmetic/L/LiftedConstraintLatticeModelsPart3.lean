/- Reading edition
Defines Boolean lifts of constraints, valued lattice models, and a prime selection
condition requiring uniform approximation of lifted rule expressions over congruent
integer coordinates.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductionsPart2

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable (T : ArithmeticCore.RuleSystem)

def CoordinateFamily : Type := T.V × Bool
instance : Zero (CoordinateFamily T) := ⟨(T.o, false)⟩
abbrev FieldInequalityAt : Type := G.StageDatum T.dep (CoordinateFamily T)
def FieldInequalityAt.withinBounds (m : ℕ) (a : FieldInequalityAt T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def FieldInequalityAt.GenericFiberDistBound (a : FieldInequalityAt T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def FieldInequalityAt.supportedAtVertex : Option T.V → FieldInequalityAt T → Prop
  | some z, a => a.y = (z, true) ∨ FieldInequalityAt.GenericFiberDistBound T a
  | none, a => a.y.2 = false
def up (s : InfiniteDepthScaling) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) : LatticeExpression (FieldInequalityAt T) :=
  x.compose_sum fun a => G.InfiniteDepthScaling.S T.dep s (G.mapConstraint (fun v => ((v, b) : CoordinateFamily T)) a)

structure LatticeModel2 (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : FieldInequalityAt T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  finiteIndex : ArithmeticCore.Rule2 T.ι T.V → ArithmeticCore.RulePiece T.ι T.V → 𝔏 → 𝔏 → ℝ
  ioNonneg : ∀ x x' : LatticeExpression (FieldInequalityAt T), 0 ≤ io (x.eval val) (x'.eval val)
  rel_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', finiteIndex r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ValuedLattice.rel S S'
  finiteIndex_triangle : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', finiteIndex r f S S'' ≤ finiteIndex r f S S' + finiteIndex r f S' S''
  supMono : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (FieldInequalityAt T)) S, finiteIndex r f (x.eval val ⊔ x'.eval val) S ≤
    finiteIndex r f (x.eval val) S + finiteIndex r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (FieldInequalityAt T)) S, finiteIndex r f S (x.eval val ⊓ x'.eval val) ≤
    finiteIndex r f S (x.eval val) + finiteIndex r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : LatticeExpression (FieldInequalityAt T)), x.everyAtom (FieldInequalityAt.withinBounds T m) → atomCount x ≤ w → Ψ v (x.eval val) ≤ ε
  pairingNonneg : ∀ v (x x' : LatticeExpression (FieldInequalityAt T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  hFlat8 : ∀ v a, FieldInequalityAt.withinBounds T m a → FieldInequalityAt.supportedAtVertex T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, finiteIndex r f (val (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s ((r.z, true) : CoordinateFamily T) {f.ϖ} r.θ))
    (val (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s (0 : CoordinateFamily T) {f.ϖ} (f.g + r.θ))) ≤ ε
  hRuleConsistent : ∀ r ∈ T.rules, ∀ x x' : LatticeExpression (FieldInequalityAt T), x.everyAtom (FieldInequalityAt.withinBounds T m) → x'.everyAtom (FieldInequalityAt.withinBounds T m) → x.everyAtom (FieldInequalityAt.supportedAtVertex T (some r.z)) →
    x'.everyAtom (FieldInequalityAt.supportedAtVertex T none) → atomCount x + atomCount x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * ValuedLattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => finiteIndex r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] LatticeModel2.rk

def LatticeModel2.approximatesStageValues {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε)
    (𝒲 : List (LatticeExpression (FieldInequalityAt T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} (ζ : GrowthScaleModels.PrimePowerCombination W T.n) (σ : ℝ) (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n))
    (labels : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ValuedLattice.val (x.eval L.val) -
    ValuedLattice.val ((x.map (G.StageDatum.map fun v : CoordinateFamily T => labels v.1)).eval (G.stageSubspace ζ E σ))| ≤ atomCount x * ε

def cmFieldPropertiesProof (s : InfiniteDepthScaling) : List (LatticeExpression (FieldInequalityAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def liftedModelPrimeRealization (s : InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
    ∃ L : LatticeModel2 T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p) (ζ : GrowthScaleModels.PrimePowerCombination W T.n) (σ : ℝ)
          (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
          PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.approximatesStageValues T (cmFieldPropertiesProof T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {T}
structure satisfiesStageHypotheses (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) : Prop where
  wf : T.WellFormed
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  hOneLeMulN2 : 1 ≤ m * s.N

variable (T)
def LatticeModel2.ev {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε) (b : Bool)
    (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end ArithmeticCore.E.LiftedConstraints
