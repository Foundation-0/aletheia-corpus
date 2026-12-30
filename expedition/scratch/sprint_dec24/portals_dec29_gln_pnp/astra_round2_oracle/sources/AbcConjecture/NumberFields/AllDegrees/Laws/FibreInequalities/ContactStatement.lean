import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def ContactStep : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.Off (0, 1) → u ≠ 0 →
    E.Off ((u : A.F), 1) → A.Fin' z → HarderNarasimhan.IsIntegerLabel z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.labelWordSubbundle e).conInt 1 z R - z.mean * E.rho e) -
        2 * R * (A.B.tauAtE ℓ (Contact.ev 0 e) (E.Gam e)).toReal ≤
      A.B.bAt ℓ ((E.Gam e).map (intCastMatrix₂ A.F (Contact.ev u e))) ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z))

def ContactFibre : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.Off (0, 1) → u ≠ 0 →
    E.Off ((u : A.F), 1) → A.Fin' z → HarderNarasimhan.IsIntegerLabel z R →
    padicValInt ℓ u * ((E.h A.mass).conInt 1 z R - z.mean * ∑ v, (E.z v).mean) - 2 * R * tauZero A E ℓ ≤
      (A.pl ℓ).b (E.fib ((u : A.F), 1)) ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z))

end AbcNumberFields.DegreeFree.Laws.CurveB
