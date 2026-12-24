/- Reading edition
Derives a bounded chart data statement from a formal lifting property, a permutation
expansion hypothesis and a fiber witness hypothesis, with conclusions depending on
undefined predicates.
-/

import P.PureShimura.B.BoundedChartDataAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartLiftingAndCosetStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
open LatticeModel
theorem chart_data_of_lifting_inputs (el : liftingProperty) (hOrderAux : PowerSeriesLiftProperties) (w : boundedFiberWitnesses) : SectionExtensionToPowerSeries := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = pIdeal p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have hProj : isEtaleModP p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.intervalProjection2
  obtain ⟨f, F, f1, f2, hLift⟩ := exists_padic_powerSeries_curve_lift IsLocalRing.residue_surjective k pa.2 (hOrderAux p 1 e.W _ hp pa l).2.2.1.2 U.intervalProjection2 hProj (ignoreExtra el hp U.pad U.intervalProjection2)
    (ignoreExtra el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.of_boundedStrip.1.2 r.of_boundedStrip.2.2.1 r.ι r.of_boundedStrip.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, hLift⟩⟩
end PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
