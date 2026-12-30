import PCurvature.Hull.Unit.Defs
import GaussianModel.Foundations.Ideles.UniformDistributionOfSites

noncomputable section
namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Theta
open Finset Filter
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : Responses K L)

structure Test where
  N : ℕ
  y : Adele K → L.Sub Unit
  isTest : IsTest N y
  off (z) : On {𝓜.site}ᶜ (y z)
  neutral (z) : Neutral (y z)
  eq_top (z) : y z = ⊤ ↔ 2⁻¹ < ‖arch z‖

variable {𝓜} in
@[simps] def Test.line (T : Test 𝓜) (x : Idele K) (z : Adele K) : Line 𝓜 where
  pts := Ideles.box x z
  mark a := if a ∈ Ideles.box x z then T.y (site x z a) else ⊤
  off a := by split; exacts [T.off _, Class.top _]
  neutral a := by split; exacts [T.neutral _, Class.top _]
  mark_eq_top h := by simp [h]

class MarksSeparate : Prop where
  out (u : Idele K) : inorm u = 1 → (u : Ideles.Class K) ≠ 1 → ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∃ T : Test 𝓜, ∀ᶠ m in atTop,
    ∀ x, inorm x ∈ Set.Icc a b → ∀ z ∈ cube K 1, 2⁻¹ < ‖arch z‖ →
      c ≤ 𝔼 i ∈ range m, dist ((T.line (u * x) z).value m 0 i) ((T.line x z).value m 0 i)

end PCurvatureTheory.Hull.Thin
