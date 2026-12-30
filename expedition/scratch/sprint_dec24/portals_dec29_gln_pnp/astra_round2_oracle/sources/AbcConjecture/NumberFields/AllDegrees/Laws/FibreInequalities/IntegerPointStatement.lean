import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def nodeValue {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.gz v 0 0 * p.1 + E.gz v 0 1 * p.2

def volume (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intCastMatrix₂ A.F t)) +
    A.B.tau t S

def EvalVolume : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 → E.Off ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.RR →
    volume A (E.Gam (j + 1)) (HarderNarasimhan.evRow p (j + 1)) ≤
      j * ht p * FiniteLengthSystem.lg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j)) + 3 * mg (4 * E.RR + 1)

def DivisionBound : Prop :=
  ∀ (A : Host) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 → A.B.toLeveledPartitionPartyModel.Word S →
    A.dg.deg (S.map (intCastMatrix₂ A.F (HarderNarasimhan.mulLin p.2 (-p.1) e))) ≤ A.dg.deg S - FiniteLengthSystem.lg S * ht p + 2 * mg (2 * e + 1)

def TorsionLower : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.Off ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).mean) * padicValInt ℓ (nodeValue E v p) *
        FiniteLengthSystem.lg ((E.Gam e).map (intCastMatrix₂ A.F (HarderNarasimhan.evRow p e))) -
      A.B.bAt ℓ ((E.Gam e).map (intCastMatrix₂ A.F (HarderNarasimhan.evRow p e)))
        ((A.pl ℓ).nu ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.tauAtE ℓ (HarderNarasimhan.evRow p e) (E.Gam e)).toReal

def StepLower : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ), IsCoprime p.1 p.2 →
    E.Off ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.Gam (j + 1)) - A.dg.deg (E.Gam j) + FiniteLengthSystem.lg (E.Gam j) * ht p - 2 * mg (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (nodeValue E v p) * Real.log ℓ) *
          FiniteLengthSystem.lg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.bAt ℓ ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j))
          ((A.pl ℓ).nu ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)) -
        volume A (E.Gam (j + 1)) (HarderNarasimhan.evRow p (j + 1)) ≤
      A.deg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j))

def PointEvalBound : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.Off ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.RR ^ 2) +
        (E.RR + (E.fib ((p.1 : A.F), (p.2 : A.F))).mean) *
          ∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (nodeValue E v p) * Real.log ℓ -
        200 * E.RR ^ 2 * Real.log (2 * E.RR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.pl ℓ).b (E.fib ((p.1 : A.F), (p.2 : A.F)))
          ((A.pl ℓ).nu ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)) -
        A.D (E.fib ((p.1 : A.F), (p.2 : A.F)))

end AbcNumberFields.DegreeFree.Laws.CurveB
