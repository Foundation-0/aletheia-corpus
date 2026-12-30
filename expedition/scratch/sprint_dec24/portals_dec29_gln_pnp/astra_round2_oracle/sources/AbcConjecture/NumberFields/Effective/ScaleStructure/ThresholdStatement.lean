import AbcConjecture.NumberFields.Effective.ScaleStructure.Assembly
import AbcConjecture.NumberFields.Plan.Part01

noncomputable section
namespace AbcNumberFields.E
open AbcFoundations

def ScaleThresholdLe : Prop := ∀ n m : ℕ, n ≤ m → AuxiliaryScaleConstant 2000 n ≤ preF m

def ExistsScaleAboveThreshold : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (preF m : ℝ) ≤ J →
    ∃ W : ScaleData d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = bW 2000 n ∧ W.C = ScaleConstant₂ 2000 n ∧ W ∈ {W : ScaleData d n | T0 ≤ W.t}

theorem existsScaleAboveThreshold_of_effectiveSetup (hW : EffectiveSetup) (hF : ScaleThresholdLe) : ExistsScaleAboveThreshold := by
  intro A d hd n m J hnm hJ
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) hJ

end AbcNumberFields.E
