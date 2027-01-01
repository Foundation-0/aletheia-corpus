import Erdos1183.TimeAncient
import Erdos1183.CapActual

/-! All uniform numerical hypotheses at a single band, ready to
use without increasing the first height during the construction. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} (v : Kit H)
open Time Word.Layout.Rows

structure Prepared (v : Kit H) (i : ℕ) : Prop where
  pos : 0 < i
  sufficient : H ≤ back i
  back : Time.back i ≤ i
  footprint : i+2 ≤ border i
  reach : Reach (Time.back i) (pad i)
  heights : ∀ J, i ≤ 2*J → J ≤ horizon i →
    Heights (Time.back i) (exacted J) i (border i) (pad i)
  thresholds : ∀ J t, i ≤ 2*J → J ≤ t → t ≤ horizon i →
    Thresholds v.book (Time.back i) (exacted J) i (border i) (pad i) (moment t) (burst i)
  billing : v.CanPost i
  earlier : Bits (2^((i+1)^8)*(ancient i*ancient i)) (stretch i)
  exact : ∀ J ≤ horizon i, exacted J ≤ i
  classSize : ∀ d : ℕ, v.book.Band i d → ∀ k : (channels (group i)).Class,
    Length (cap v.book i (v.book.tier i d) k) i d
      (factor v.book i (v.book.tier i d)*(channels (group i)).U k)
  scale : ∀ J ≤ i, ∀ s : ℕ, 2^i ≤ 2*s → s ≤ 4*2^i →
    Scale J i s (budget i : ℝ)

theorem prepared : ∀ᶠ i in atTop, v.Prepared i := by
  filter_upwards [eventually_ge_atTop 2,back_large.eventually (eventually_ge_atTop H),
    back_before,border_large 2,pad_reach,conditions,Time.tests v,v.funded,menus,exact_safe,
    v.cap_limits,scale,front_big 2 2,pad_price] with i hi hh hb hg hr hc ht hf hm he hl hs hp hd
  have h₁ : i < border i := by omega
  have hq (t : ℕ) (ht : i ≤ 2*t) : border i ≤ slab t := by
    refine le_trans ?_ ((hp.trans (front_mono ht)).trans (Nat.le_add_right _ _))
    have hh : lg i ≤ i := Nat.log_le_self .. 
    unfold border
    nlinarith only [Nat.mul_le_mul_left i hh,Nat.zero_le i,Nat.zero_le (i^2)]
  refine ⟨by omega,hh,hb,by omega,hr,?_,?_,hf,hm,he,hl,hs⟩
  · intro J hj hu
    exact hc J (horizon i) _ _ hj hu le_rfl h₁ (hq _ (hj.trans (Nat.mul_le_mul_left _ hu))) hd
  · intro J t hj hu hy
    exact ht J t _ _ hj hu hy h₁ (hq t (by omega)) hd
end Kit
end Design
end
end Erdos1183.Growth
