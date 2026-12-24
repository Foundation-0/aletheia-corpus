/- Reading edition
Defines a common index type and combines products of quartic coordinates with level-four
theta values evaluated at four times the argument.
-/

import P.Periods.A.ArithmeticThetaSystemsAndHeightGrowth

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois

abbrev CombinedThetaIndex (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ LayeredIndex (Fin g) 4

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

noncomputable def combinedThetaCoords (Z : ThetaCoordinateUniformization c u k) (a : V (Fin g)) : CombinedThetaIndex g m → ℂ :=
  Sum.elim (fun p => Z.fourFormProduct p.1 a * Z.fourFormProduct p.2 a ^ 63) (scaledTranslatedThetaChar 4 Z.Ω (4 • a))

end PeriodLatticeRealization.ConcreteEstimates.LawExists
