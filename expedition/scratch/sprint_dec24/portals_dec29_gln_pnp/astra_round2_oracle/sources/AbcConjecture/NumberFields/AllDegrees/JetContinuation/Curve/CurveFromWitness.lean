import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement
import AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace CurveFromWitness

theorem inner_self_eq_norm_sq_frame {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n}
    {ξ : CombOver W n} {κ : ℝ} (hR : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → NameSampleSpace → ZMod (p ^ n)} (hZ : Unif (fun ω α => Z α ω)) {w w' : Matrix σ A (Witt p)}
    (hw : IsFrame w) (hw' : IsFrame w') (a : σ × Fin n → ℝ≥0) :
    ip (ξ Z w' a) (ξ Z w' a) = nrm (ξ Z w a) ^ 2 := by
  rw [← coneInner_self, hR.gram Z w' a a hZ hw', hR.gram Z w a a hZ hw]

theorem deg_le_hS {p : ℕ} [Fact p.Prime] (W : JetTheory.ResData p) {k : ℕ}
    {N : Fin k → OnePoint (JetTheory.Kb p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M) (hc : c.HasFiniteCurveDegree) (s : OnePoint (JetTheory.Kb p)) :
    ∑ v, c.con (N v) (u v) - c.dg ≤ ip (hS p N u s) (c.fib s) := by
  classical
  have hle := (JetTheory.isHarderNarasimhan_strongCurve p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [HarderNarasimhan.CurveFiltration.Deg, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have exists_place_above₆ := HarderNarasimhan.CurveFiltration.inner_le_inner_fiber c (JetTheory.hC p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [JetTheory.hC_fib] at exists_place_above₆
  unfold hS
  rw [coneInner_comm]
  linarith

end CurveFromWitness

open CurveFromWitness in
theorem curveFromWitness : CurveFromWitness := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZ hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZ hw hinj hI hN hs
  have hK : Function.Injective (fun v => ptK (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := deg_le_hS W hK (fun v => ξ Z (shearRows top bot (N v : Witt p) w) a) c hc.fin (residuePoint s)
  rw [hc.fib] at key
  have hdeg := hc.deg
  simp only [inner_self_eq_norm_sq_frame hR hZ hw (Layer.FibreRep.isFrame_shearRows hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdeg
  linarith

end AbcNumberFields.DegreeFree.Continued.Curve
