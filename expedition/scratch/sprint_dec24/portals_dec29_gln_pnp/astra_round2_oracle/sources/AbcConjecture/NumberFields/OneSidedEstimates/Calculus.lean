import AbcConjecture.NumberFields.SharpBound.Main
import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs

namespace AbcNumberFields.OneSided
def cornerDepth (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def inverseCornerMassBound (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * cornerDepth (c * n) ^ 2) *
  (128 * n ^ 3 * cornerDepth (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def machineBound (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * inverseCornerMassBound c n E ^ 2)
def gapInverse (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def localBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (gapInverse s k) (Sharp.templateSize a s n k) + 1) * Sharp.templateSize a s n k
def calcBound (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Sharp.homogBound (localBound (machineBound L))
end AbcNumberFields.OneSided

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.OneSided
open AbcFoundations AbcFoundations.Heights E
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)
open AbcFoundations.WittJets.WittPolynomials (O PolynomialsDegreeLT weightedDegreeLT indGt towerIndicator auxiliaryPoint ev)
open AbcFoundations.JetTheory (Kb)

section Words
variable {ι V : Type}
def joinAt (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : LatticeWord (Letter ι V) :=
  .sups (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def narrow (e : ℝ) : Letter ι V → Letter ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def IndexGe (x : ℝ) : Letter ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def source (lvl : V → ℝ) (r : Rule ι V) : LatticeWord (Letter ι V) := .atom (.t r.z r.T (lvl r.z))

structure LengthLaws [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : LatticeWord (Letter ι V) → LatticeWord (Letter ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weightedDegreeLT p dep (Kb p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ indGt dep (Kb p) (auxiliaryPoint p (Kb p) (y v)) (towerIndicator T) ((c - a - 2 * e) * N)) →
      ev (Kb p) dep (auxiliaryPoint p (Kb p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (joinAt w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : LatticeWord (Letter ι V)) (F : O (Kb p) dep), T.Nonempty → 3 * e ≤ a →
    K.All (Letter.IsBoundedAdmissibleLetter k) → wordSize₂ K ≤ k → ev (Kb p) dep (auxiliaryPoint p (Kb p) (y z)) F ≠ 0 →
    (∀ G ∈ weightedDegreeLT p dep (Kb p) 1 (3 * e * N), ∃ h : F * G ∈ PolynomialsDegreeLT p dep (Kb p) N,
      (⟨F * G, h⟩ : PolynomialsDegreeLT p dep (Kb p) N) ∈ BlockC.WordSpace₂ p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end Words

def AutomorphicFormDictionary (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : Scale, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
      (X : G.BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      WittJets.Exact ζ (σ ^ 2) → JetTheory.Unif (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      LengthLaws p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ValLat.rel (G.evP s ζ X σ y (x.map (narrow (1 / E)))) (G.evP s ζ X σ y (x'.map (narrow (1 / E))))

section Rules
variable (T : Template) (lvl : T.V → ℝ)
def RulesBelow (len : LatticeWord (Letter T.ι T.V) → LatticeWord (Letter T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (source lvl r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (source lvl r) f.P + len (source lvl r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def LengthRuleAt (s : Scale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → lp M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ValQ T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : JetTheory.ResData p) (ζ : Comb W T.n)
      (σ : ℝ) (X : G.BlockVariableName T.dep → JetTheory.NameSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ WittJets.Exact ζ (σ ^ 2) ∧
      JetTheory.Unif (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, Reps q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesBelow T lvl (fun x x' => ValLat.rel (G.evP s ζ X σ y' x) (G.evP s ζ X σ y' x'))
          (fun v l => lp (y v l) / J) 0 (1 / m)
def HoldsLength (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → lp M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, ValQ T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, Reps q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        LengthLaws p T.dep N e T.k y' len ∧ RulesBelow T lvl len (fun v l => lp (y v l) / J) (2 * e) (1 / T.k)
def Spaced (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ lvl r.z ∧ lvl r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).All (IndexGe (2 * e))
end Rules

def LengthRule (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : Template) (lvl : T.V → ℝ) (s : Scale) (m : ℕ) (J : ℝ),
  MachineQ.Hyp T s m → (∀ r ∈ T.rules, 0 ≤ lvl r.z ∧ lvl r.z ≤ T.k) → L T.n m ≤ J → LengthRuleAt T lvl s m (L T.n m) J
def MachineBelow (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : Template) (lvl : T.V → ℝ) (c E : ℕ), T.IsWellFormedTemplate →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → Spaced T lvl (1 / E) →
  HoldsLength T lvl (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def LengthRuleOf : Prop := Three.LevelExists → LengthRule Three.lengthBound
def MachineOf : Prop := AutomorphicFormDictionary inverseCornerMassBound → ∀ L, LengthRule L → MachineBelow (machineBound L)
def LocalOf : Prop :=
  Elimination.SpanWith Elimination.gridBound → ∀ F, MachineBelow F → Sharp.ShapesBelow CalcQ (localBound F)
def HeightBoundLe : Prop := Sharp.SizeBound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (Sharp.depth j + 1) ^ 2 ≤ m → L (Sharp.depth j + 1) m ≤ m ^ K) →
  Sharp.heightBound (calcBound L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (Sharp.depth j + 1) ^ 2 * K)

end AbcNumberFields.OneSided
