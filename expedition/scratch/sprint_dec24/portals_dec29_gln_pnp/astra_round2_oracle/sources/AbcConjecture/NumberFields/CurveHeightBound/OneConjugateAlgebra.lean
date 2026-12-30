import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WeightLaws
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.CharpolyWeights
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RankBound
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.SmallRepresentative
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RepresentativeDerivation
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DerivationEquationInsoluble
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NonvanishingRepresentative
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.BoundedWeightRepresentative
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittCarry
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.AffineData
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.Projector
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProjectorWeight
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.HomogeneousCofactors
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.CoprimeForms
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.OneConjugateAssembly

namespace AbcNumberFields.D

theorem algOne_of_homogeneousRep (h9 : HomogeneousRep) : AlgOne :=
  algOne_of weight_laws charpoly_coeff_weight rank_bound (small_rep rank_bound) rep_d0 not_dvd_d0
    (point_rep weight_laws (small_rep rank_bound) rep_d0 not_dvd_d0) (rep_weights weight_laws) witt_carry
    (affine_data_of weight_laws charpoly_coeff_weight) h9 projector projector_weight homogeneous_cofactors
    mem_span_pow_of_homogeneous jetAlgebraOfLaws_holds

end AbcNumberFields.D
