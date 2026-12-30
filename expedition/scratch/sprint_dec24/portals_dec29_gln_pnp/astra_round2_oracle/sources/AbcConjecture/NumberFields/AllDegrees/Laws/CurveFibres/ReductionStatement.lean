import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

def RedDataExists : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (π : A.FieldPair),
    2 * H < (π.1 : ℕ) → (∃ E' : HarderNarasimhan.Data (A.A₀.res π.1).M k, C.E.IsRed π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def RedGamLength : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (P : Nat.Primes) (s : Finset (A.O →+* Witt P))
    (E' : (A.O →+* Witt P) → HarderNarasimhan.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.IsRed ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FiniteLengthSystem.lg (E.Gam e) ≤ FiniteLengthSystem.lg ((E' τ).Gam e)) ∧
    ∑ τ ∈ s, (FiniteLengthSystem.lg ((E' τ).Gam e) - FiniteLengthSystem.lg (E.Gam e)) ≤
      A.dim * (A.B.tauAtE P (SectionHeight.gate (SectionHeight.co E.gz E.R e))
        ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))).toReal

def RedFiberDist : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (π : A.FieldPair) (E' : HarderNarasimhan.Data (A.A₀.res π.1).M k) (s : A.O), E.IsRed π E' →
    E'.Off (Pair.res π s, 1) →
    dist (A.reduceFiltration₂ π (E.fib ((s : A.F), 1))) (E'.fib (Pair.res π s, 1)) ^ 2 ≤
      4 * E.RR * ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg ((E'.Gam (j + 1))) - FiniteLengthSystem.lg (E.Gam (j + 1)))

def StrongFiberEq : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (π : A.FieldPair)
    (E' : HarderNarasimhan.Data (A.A₀.res π.1).M k) (s : A.O), C.E.IsRed π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.Off (Pair.res π s, 1) →
    hS π.1 (fun v => ptK (N v : ZMod π.1)) (fun v => A.reduceFiltration₂ π (z v)) (residuePoint (π.2 s)) =
      E'.fib (Pair.res π s, 1)

end AbcNumberFields.DegreeFree.Laws.CurveA
