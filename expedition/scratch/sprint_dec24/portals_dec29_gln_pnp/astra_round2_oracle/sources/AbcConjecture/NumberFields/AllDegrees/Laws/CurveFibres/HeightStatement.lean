import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Defs
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

def VolumeBound : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toLeveledPartitionPartyModel.Word S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intCastMatrix₂ A.F t)) +
      A.B.tau t S ≤ FiniteLengthSystem.lg (S.map (intCastMatrix₂ A.F t)) * Real.log q + 2 * mg (Fintype.card ι + Fintype.card κ)

def DegGraph : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toLeveledPartitionPartyModel.Word Λ →
    A.dg.deg (SectionHeight.graph (intCastMatrix₂ A.F t) Λ) ≤
      A.dg.deg (Λ.comap (intCastMatrix₂ A.F t)) + mg (Fintype.card ι + Fintype.card κ)

def DegComap : Prop :=
  ∀ (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toLeveledPartitionPartyModel.Word Λ → 1 ≤ N → supNorm t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).oplus Λ).map (intCastMatrix₂ A.F (SectionHeight.gate t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.tauAtE ℓ (SectionHeight.gate t) ((⊤ : A.M.Sub ι).oplus Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * mg (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.comap (intCastMatrix₂ A.F t))

def DegLam : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k), A.dg.deg (SectionHeight.lam E.z E.R) = ∑ v, -A.D (E.z v)

def GamLower : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.RR → e ≤ 2 * E.RR + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.tauAtE P (SectionHeight.gate (SectionHeight.co E.gz E.R e))
      ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))).toReal -
      90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR) ≤ A.dg.deg (E.Gam e)

def DegFinZero : Prop := ∀ (A : Host) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def TelescopeStep : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (s : A.O), E.Off ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (shiftGam E s (e + 1)) ≤ A.dg.deg (shiftGam E s e) +
      A.deg ((E.Gam (e + 1)).map (evRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def TaylorImage : Prop :=
  ∀ (A : Host) (s : A.O) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toLeveledPartitionPartyModel.Word S →
    A.dg.deg S - e * (e * (Real.log 2 + lh s) + fieldLoss A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (toField (formMat (shiftMat s) e)))

end AbcNumberFields.DegreeFree.Laws.CurveA
