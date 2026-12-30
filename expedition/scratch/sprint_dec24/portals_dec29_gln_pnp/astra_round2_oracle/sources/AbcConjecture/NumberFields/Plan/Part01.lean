import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

namespace AbcNumberFields.E
open UniformInequality
def preF (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def mqF (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def cqF (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (BlockC.szC k) + 1) * BlockC.szC k
def hgF (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def calcF (D P : ℕ → ℕ) : ℕ → ℕ := hgF (cqF (mqF D P))
end AbcNumberFields.E

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights MvPolynomial UniformInequality
open AbcFoundations.WittJets (LatticeWord Scale)

structure ValQ (T : Template) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (lp (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  plc : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
      2 * lp (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def Reps {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def HoldsQ (T : Template) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → lp M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ValQ T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, Reps q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.RulesAt p N y' fun v l => lp (y v l) / J
def MachineQAt (F : ℕ → ℕ) : Prop := ∀ T : Template, T.IsWellFormedTemplate → (∀ l, T.τ l ≤ 1) → HoldsQ T (F T.k) (F T.k)

def DicAt (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : Scale, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
      (E : G.BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      WittJets.Exact ζ (σ ^ 2) → JetTheory.Unif (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relLengthModPrime s ζ E σ ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) → x'.All (Letter.IsBoundedAdmissibleLetter k) →
        WittJets.AutomorphicFormDictionary.wordSize₂ x + WittJets.AutomorphicFormDictionary.wordSize₂ x' ≤ k →
        |ValLat.rel (G.evP s ζ E σ y x) (G.evP s ζ E σ y x') - G.relLengthModPrime s ζ E σ * dr p dep (s.N * σ) y x x'| ≤
          1 / k * G.relLengthModPrime s ζ E σ

def DicEff : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DicAt F

def RulesFor (T : Template) (len : LatticeWord (Letter T.ι T.V) → LatticeWord (Letter T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def PreQAt (T : Template) (s : Scale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → lp M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ValQ T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : JetTheory.ResData p) (ζ : Comb W T.n) (σ : ℝ)
      (E : G.BlockVariableName T.dep → JetTheory.NameSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ WittJets.Exact ζ (σ ^ 2) ∧
      JetTheory.Unif (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, Reps q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesFor T (fun x x' => ValLat.rel (G.evP s ζ E σ y' x) (G.evP s ζ E σ y' x')) (fun v l => lp (y v l) / J) (1 / m)
def PreQ (F : ℕ → ℕ) : Prop := ∀ (T : Template) (s : Scale) (m : ℕ), T.IsWellFormedTemplate →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → PreQAt T s m (F m) J
def MachineQOf : Prop := ∀ D P : ℕ → ℕ, DicAt D → PreQ P → MachineQAt (mqF D P)

def CalcQ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ lp (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (lp (w j f) / J)) →
    M ≠ 0 → lp M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (lp (y l) - e l * Real.log q) ≤ J) →
      (∀ i, Slow k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, Reps q ((p : ℤ) ^ n) y e z → BlockC.CalculusConclusionAtPrime n s k p z ρ (fun j f => X (pl j f)) g τ γ
def CalcQWith (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → CalcQ ι κ φ n s k (F k) (F k)
def CalcEff : Prop := ∃ F : ℕ → ℕ, Computable F ∧ CalcWith F
def CalcQOf : Prop := ∀ F : ℕ → ℕ, MachineQAt F → CalcQWith (cqF F)
def Homog : Prop := ∀ F : ℕ → ℕ, CalcQWith F → CalcWith (hgF F)
def NatOf : Prop := ∀ n A : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree 1 (1 / (n + 1)) A → AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (3 ^ A : ℕ)

theorem calcWith_calcF {D P : ℕ → ℕ} (hD : DicAt D) (hP : PreQ P) (h₁ : MachineQOf) (h₂ : CalcQOf) (h₃ : Homog) :
    CalcWith (calcF D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def UniformEffOf : Prop := ∀ (integralCoordDegreeBound : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable integralCoordDegreeBound → Computable₂ cF → CalcOOf integralCoordDegreeBound → FieldStage cF →
  AlgStage → Glue → EffectiveCertificate → CalcEff → AbcVojtaHyperbolicity.UniformEff
def AbcQEffOf : Prop := AbcVojtaHyperbolicity.UniformEff → AbcVojtaHyperbolicity.AbcQEff
def CompCalcF : Prop := Computable preF ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (calcF D P)
theorem uniformOne_of (h : AbcVojtaHyperbolicity.UniformEff) : AbcVojtaHyperbolicity.UniformOne :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end AbcNumberFields.E
