/- Reading edition
Combines the canonical height input with a doubly exponential bound to derive both
required conclusions for each admissible pair of parameters.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.C.CommonParametersAndThetaWronskians

theorem PureShimuraBounds2.J.paired_bounds_of_height_and_growth (lv : PureShimura2.F.CanonicalHeights2) {F : ℕ → ℕ} (h : ThetaCoordinateBounds.BoundedFormProperty F) : ThetaChartSetup.TorsionEmbeddingInputs F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, PureShimuraBounds2.ThetaChartSetup.weight_property_of_expansion lv d.1⟩, e⟩⟩
