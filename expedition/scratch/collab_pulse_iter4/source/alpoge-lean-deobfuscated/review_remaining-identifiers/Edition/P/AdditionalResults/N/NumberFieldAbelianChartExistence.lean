/- Reading edition
Use the finite tables and the elimination height estimate from the effective Vojta
argument to obtain finite chart presentations for abelian varieties over number fields.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements
import P.AdditionalResults.A.AbelianPeriodModelArithmeticTransfer
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace AbelianSetting2

open NumberField

theorem abelian_charts_exist : AbelianChartsExist := by
  intro K _ A
  obtain ⟨tableData, lists⟩ := mainStatement_holds2
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, hTableSpec⟩ := tableData.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (hTableSpec A).2.2.1.toFinset
  have good : A.HasGoodReductionAwayFrom A.dimension7 δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, hChartExists⟩ :=
    (((lists _ _).1 ArithmeticCore.EffectiveDiophantineBounds2.vojta_elimination_height_bound).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := hChartExists
  exact ⟨_, ⟨c⟩⟩

end AbelianSetting2
