import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessSumStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneStatement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

open Classical in
def OrderWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β', Interlace (fun i => a (top β', i)) fun i => a (bot β', i)) →
    IsPlaneCurve ξ κ Z w (top β) (bot β) (orderWeight (top β) (bot β) j)
      (insert ((s.coeff 0 : JetTheory.Kb p)) (Finset.univ.image fun v => ((N v : Witt p).coeff 0 : JetTheory.Kb p))) c →
    IsWitness ξ κ Z w top bot N s a (θ • orderWeight (top β) (bot β) j) (θ • c)

def CurveLawOfOrders : Prop := CurveLabelLip → CurveFromWitness → WitnessBoxAt → WitnessConst → OrderWitness →
  OneOrderStd → OneOrderTransport → Continued.OrbitCongrAll → CurveLawOf

end AbcNumberFields.DegreeFree.Continued.Curve
