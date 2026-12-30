import AbcConjecture.NumberFields.Effective.ScaleStructure.LevelDefs
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

def BdMono : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
def BdMul : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x * y) (w + w')
def BdAdd : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x + y) (max w w' + 1)
def BdPow : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
def BdSqrt : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
def BdNat : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
def BdSum : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)

def MostMono : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.Most m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.Most m' q'
def MostAnd : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.Most m q → S.Most m' q' → S.Most (m + m') fun P => q P ∧ q' P
def MostAll : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.Most m (r i)) → S.Most (s.card * m) fun P => ∀ i ∈ s, r i P
def MostExists : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.Most m q → m < S.W.card → ∃ P ∈ S.W, q P
def MostOfForall : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.Most 0 q
def MostOfSum : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.Most (2 * T / ε) fun P => f P ≤ ε
def MostNotDvd : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.Most (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def LiftsAtJ {A : Arith} (d : Degree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), JetTheory.Jets (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → JetTheory.hi ((Real.log J)⁻¹ ^ 2) l ≤ JetTheory.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        JetTheory.Jets (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').CurveNorms ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → JetTheory.HasSize J z L →
        ∃ (y : A.M.F) (bad : Finset ℕ), A.Fin' y ∧ y.mean = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * JetTheory.lo ((Real.log J)⁻¹ ^ 2) l *
            JetTheory.wd ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (bad.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ (E : NameSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset Name), Unif E →
            Var.IsVariableOn (Setoid.ker E) I → Var.IsVariableOn (Setoid.ker L) I →
            JetTheory.nameCountingProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def LiftsAtAll : Prop := ∀ {A : Arith} (d : Degree A) (c₀ : ℝ), d.HeightLaws c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  LiftsAtJ d (fun p _ _ _ 𝒥 => WittJets.HasExact (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def ExistsTiledExactSetup : Prop := ∀ {A : Arith} (d : Degree A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.HeightLaws c₀ → Big n b C c₀ J (Real.log J) →
  LiftsAtJ d (fun p _ _ _ 𝒥 => WittJets.HasExact (p := p) 𝒥) n 10 2 b C J →
  ∃ W : ScaleData d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def mW (M n : ℕ) : ℕ := max (max n 10) M
def bW (M n : ℕ) : ℕ := 17 * 1755 ^ n + mW M n + 5
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
def ScaleConstant₂ (M n : ℕ) : ℕ := max (bW M n * cW n) (10 * ((n + 4) * 10 + 21))

def ExponentBound₂ (M n : ℕ) : ℕ := ScaleConstant₂ M n + 10 * (bW M n + 30) + bW M n * cW n
def ScaleNatParameter (M n : ℕ) : ℕ := ExponentBound₂ M n ^ 2 + 10 ^ 6 * (mW M n + 1) ^ 3 + ScaleConstant₂ M n + 11 * n + 20 + 10 ^ 30
def AuxiliaryScaleConstant (M n : ℕ) : ℕ := 3 ^ ScaleNatParameter M n

def SetupArithmetic : Prop := ∀ (M n : ℕ) (J : ℝ), (AuxiliaryScaleConstant M n : ℝ) ≤ J → T0 ≤ Real.log J ∧
  10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (bW M n * cW n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → Big n (bW M n) (ScaleConstant₂ M n) c₀ J (Real.log J)

def EffectiveSetup : Prop := ∀ {A : Arith} (d : Degree A) (c₀ : ℝ) (M : ℕ), d.HeightLaws c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (AuxiliaryScaleConstant M n : ℝ) ≤ J →
    ∃ W : ScaleData d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = bW M n ∧ W.C = ScaleConstant₂ M n ∧ W ∈ {W : ScaleData d n | T0 ≤ W.t}

def ScaleSumLifts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (bad : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y ⌊W.t ^ (W.b + 5)⌋₊) ∧ IsSumLift d W.c₀ W.b W.C W.J (kap W.J W.Λ) W.ζ j z (JetTheory.sized z 0) y bad err

def CurveTile : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : JetTheory.Jets W n η Λ) (l : ℝ),
  𝒥.CurveNorms → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ JetTheory.hi η x ≤ l) → 2 * k + 8 ≤ p →
  CurveBoundAt (tile 𝒥) (∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) α γ a k
    (η * (n * ∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def WindowPrimeCount : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (primes J : ℝ)

def KapNum : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n),
  ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ kap W.J W.Λ ∧ kap W.J W.Λ ≤ WittJets.windowFirstMoment (eta W.J) W.Λ ∧
  WittJets.windowFirstMoment (eta W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * kap W.J W.Λ ∧
  WittJets.windowFirstMoment (eta W.J) W.Λ ≤ 2 / 5 * ((lamOf W.b W.J : ℕ) : ℝ) ^ 2

def windowPrimes (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace ScaleData
variable {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n)
def ρLW : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def hLW : ℝ := 3 / √W.t
def aLW : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def eLW : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def eXW : ℝ := √(2 * n) * eta W.J * (lamOf W.b W.J : ℝ)
def curveBoundError (k : ℕ) (s : ℝ) : ℝ := eta W.J * (n * kap W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lamOf W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end ScaleData

def GoodWindowPrimes : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (primes J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((windowPrimes J) \ B).card ∧
    ∀ P ∈ windowPrimes J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def GoodWindowPrimesReduction : Prop := WindowPrimeCount → GoodWindowPrimes

def LevLifts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y W.ρLW ∧ d.D y ≤ (1 + W.hLW) * ((j : ℕ) + 1) * kap W.J W.Λ * z + W.aLW ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primes W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ windowPrimes W.J, P ∉ B → ∃ E, HatAt ((P : ℕ) ^ n) (fun _ : Unit => JetTheory.sized z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.eLW
def LevLiftsOf : Prop := ScaleSumLifts → LevLifts

def WindowCurveBound : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n),
  (∀ P ∈ windowPrimes W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    CurveBoundAt (W.ζ P) (kap W.J W.Λ) α γ a k (W.curveBoundError k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.curveBoundError k s ∧ W.curveBoundError k s ≤ n * ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def WindowCurveBoundOf : Prop := CurveTile → WindowCurveBound

def LevZeta : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n), ∀ P ∈ windowPrimes W.J,
  IsZeta (W.ζ P) (kap W.J W.Λ) (kap₁ W.J W.Λ) (lamOf W.b W.J) ∧
  WittJets.Exact (W.ζ' P) (WittJets.windowFirstMoment (eta W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Unif (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.eXW * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Unif (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def ExistsLev : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : ScaleData d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : Lev d n, Num S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def ExistsLevOf : Prop := GoodWindowPrimes → LevLifts → WindowCurveBound → LevZeta → KapNum → ExistsLev

def NumSmall : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ), Num S b J t →
  Big n b C S.c₀ J t → S.lost ≤ 5 * J ^ 5 ∧ S.tr ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.fano p ≤ S.lam / t ^ 6

def SetupLemmas : Prop :=
  BdMono ∧ BdMul ∧ BdAdd ∧ BdPow ∧ BdSqrt ∧ BdNat ∧ BdSum ∧
  MostMono ∧ MostAnd ∧ MostAll ∧ MostExists ∧ MostOfForall ∧ MostOfSum ∧ MostNotDvd ∧
  EffectiveSetup ∧ ExistsLev ∧ NumSmall

end AbcNumberFields.E
