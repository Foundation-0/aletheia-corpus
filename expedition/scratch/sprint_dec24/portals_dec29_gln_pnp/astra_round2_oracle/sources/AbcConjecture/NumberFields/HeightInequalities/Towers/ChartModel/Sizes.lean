module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.Assembly

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Gate
open AbcNumberFields.V.Four AbcNumberFields.TorusTowers

def chartModelBound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def ChartModelBounds : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + valueCount N s' W ≤ chartModelBound a g ∧ valueSize N g W D l' ≤ chartModelBound a g ∧
    2 * (chartTransferSize N g W D l' + 1) * (valueCount N s' W * valueSize N g W D l' + 1) ≤ chartModelBound a g ∧
    chartCount N s' W + 3 * (N + 1) ^ 2 + 4 ≤ chartModelBound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ chartModelBound a g ∧
    chartModelBound a g ≤ fair a g

def ChartModelFromStages : Prop := CombinedEtale → PointValues → SpanBasis → LegalCharts → FitOfModel → ChartModelBounds →
  ChartModelOf

end AbcNumberFields.Extra.Towers.Gate
