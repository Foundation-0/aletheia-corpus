import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.Defs

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def HeightAsSum : Prop :=
  ∀ (A : Host) (y : A.M.F) (R : ℕ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg (y.step i)

def SectionDegree : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (e : ℕ), e ≤ 2 * E.RR + 1 → 1 ≤ E.RR →
    ∑ v, -A.D (E.z v) - 300 * (E.RR : ℝ) ^ 2 * Real.log (2 * E.H * E.RR) ≤ A.dg.deg (E.Gam e)

def EvalKernelImage : Prop :=
  ∀ (A : Host) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toLeveledPartitionPartyModel.Word S →
    A.dg.deg S + A.B.tau (Contact.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (intCastMatrix₂ A.F (Contact.ev 0 e))) +
        A.dg.deg (S.map (intCastMatrix₂ A.F (Contact.ev 0 e))) + 2 * mg (e + 1)

def MulTBound : Prop :=
  ∀ (A : Host) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toLeveledPartitionPartyModel.Word S →
    A.dg.deg (S.map (intCastMatrix₂ A.F (Contact.mulFirstVarMatrix e))) ≤ A.dg.deg S + 2 * mg (2 * e + 1)

def TorsionStep : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k), E.Off (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.tauAtE ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.Gam e) - A.dg.deg (E.Gam (e + 1)) + A.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) +
        4 * mg (2 * e + 2)

def TorsionSum : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k), E.Off (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, tauZero A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.fib (0, 1)) + 400 * (E.RR : ℝ) ^ 2 * Real.log (2 * E.H * E.RR)

end AbcNumberFields.DegreeFree.Laws.CurveB
