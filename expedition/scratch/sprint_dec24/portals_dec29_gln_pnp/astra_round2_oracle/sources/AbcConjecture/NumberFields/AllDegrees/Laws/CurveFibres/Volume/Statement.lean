import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def volume (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intCastMatrix₂ A.F t)) +
    A.B.tau t S

def BarBasics : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.bar ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι ∧ A.B.bar ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.bar ℓ (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) = A.B.bar ℓ S ⊓ PP.Sub.comap t ⊥ ∧
    (A.B.bar ℓ S).map t ≤ A.B.bar ℓ (S.map (intCastMatrix₂ A.F t))

def TauAtMul : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.tauAtE ℓ (s * t) S + A.B.tauAtE ℓ t (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tauAtE ℓ s (S.map (intCastMatrix₂ A.F t)) + A.B.tauAtE ℓ t S

def TauAtSmul : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.tauAtE ℓ (q • t) S =
      A.B.tauAtE ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteLengthSystem.lg (S.map (intCastMatrix₂ A.F t)))

def TauAtSplit : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.tauAtE ℓ t S = 0

def TauAtCongr : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ PP.Sub.comap (intCastMatrix₂ A.F t - intCastMatrix₂ A.F t') (⊥ : A.M.Sub κ) → A.B.tauAtE ℓ t S = A.B.tauAtE ℓ t' S

def DegBotTop : Prop :=
  ∀ (A : Host) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def VolMul : Prop :=
  ∀ (A : Host) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toLeveledPartitionPartyModel.Word S →
    volume A S (s * t) + volume A (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      volume A S t + volume A (S.map (intCastMatrix₂ A.F t)) s

def VolImg : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toLeveledPartitionPartyModel.Word S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    volume A S g ≤ FiniteLengthSystem.lg S * Real.log q + sumLogRowSupport g

def VolProj : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toLeveledPartitionPartyModel.Word X →
    volume A X (fstProjMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def VolSmulIncl : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toLeveledPartitionPartyModel.Word K → q ≠ 0 →
    volume A K (q • inrMatrix κ ι) = FiniteLengthSystem.lg K * Real.log |(q : ℝ)|

def VolCongr : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ PP.Sub.comap (intCastMatrix₂ A.F t - intCastMatrix₂ A.F t') (⊥ : A.M.Sub κ) → volume A S t = volume A S t'

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
