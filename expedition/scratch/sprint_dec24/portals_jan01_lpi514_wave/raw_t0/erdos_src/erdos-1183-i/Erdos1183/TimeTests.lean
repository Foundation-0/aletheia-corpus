import Erdos1183.TimeOrder
import Erdos1183.TimeHigh
import Erdos1183.TimeOpen

/-! All five near-stage thresholds for the actual inverse cutoff,
epoch disclosure, gate height and common assignment boundary. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
open Design

theorem cost_latest : ∀ᶠ i in atTop, ∀ J ≤ horizon i,
    costLog (exacted J) ≤ rank i/4 := by
  filter_upwards [future_small,cost_early] with i h he
  intro J hj
  have := lg_mono hj
  apply he
  rw [exacted,show lg (2^(4*lg J/5)) = 4*lg J/5 from Nat.log_pow (by decide) _]
  omega

theorem slab_price : ∀ᶠ i in atTop, ∀ t ≤ horizon i, slab t ≤ envelope i := by
  filter_upwards [height_upper] with i h
  intro t ht
  exact (slab_mono ht).trans (h.trans
    (Nat.pow_le_pow_right (by decide) (by omega : rank i/8 ≤ rank i/4)))

theorem conditions : ∀ᶠ i in atTop, ∀ J t g M, i ≤ 2*J → J ≤ t → t ≤ horizon i →
    i < g → g ≤ slab t → Bits M (envelope i) →
    Heights (back i) (exacted J) i g M := by
  filter_upwards [earlier_exact,back_low,cost_latest,slab_price] with i he hb hc hs
  intro J t g M hi hj ht hg hu hm
  exact ⟨he J hi,hb,hc J (hj.trans ht),hg,hu.trans (hs t ht),hm⟩

theorem tests {H : ℕ} (v : Kit H) :
    ∀ᶠ i in atTop, ∀ J t g M, i ≤ 2*J → J ≤ t → t ≤ horizon i →
    i < g → g ≤ slab t → Bits M (envelope i) →
    Thresholds v.book (back i) (exacted J) i g M (moment t) (burst i) := by
  filter_upwards [v.tests,conditions,order_room] with i hv hc ho
  intro J t g M hi hj ht hg hu hm
  exact hv (hc J t g M hi hj ht hg hu hm) (ho t ht)
end Time
end
end Erdos1183.Growth
