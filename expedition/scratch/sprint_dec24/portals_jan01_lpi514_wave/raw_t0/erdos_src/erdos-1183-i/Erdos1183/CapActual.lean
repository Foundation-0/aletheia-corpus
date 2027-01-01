import Erdos1183.CapReserve
import Erdos1183.CapRadix
import Erdos1183.CapLoss
import Erdos1183.CapLength

/-! All class length conditions at once, for every late physical
band, every allowed dyadic tier and every fast step class. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
open Word.Layout.Rows
namespace Kit
variable {H : ℕ} (v : Kit H)

theorem limits : ∀ᶠ i in atTop, ∀ {d w}, v.book.ScaleBand i d w →
    ∀ k : (channels (group i)).Class, Length (cap v.book i w k) i d
      (factor v.book i w*(channels (group i)).U k) := by
  filter_upwards [v.volume_saving,v.hidden_small 32 (by decide),budget_small,
    eventually_ge_atTop 32] with i hv hh hb hi
  intro d w hs k
  have ht := (valid (group i)).u_pos k
  have hu := (valid (group i)).u_le k
  have hd := (v.place (by omega : 0 < i)).1.trans hs.lower
  have he := hs.upper.trans (v.place (Nat.succ_pos i)).2
  have h₁ := hs.save (fun j _ => v.sparse j) (hv _ hu)
  have h₂ := (Bits.refl 1).mul hh
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show i/4096 ≤ i/32 by omega)
  apply length hi (hb.trans h₃) hd he (Nat.mul_pos hs.factor_pos ht) h₁
  exact hs.loss.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ht) h₂.le)

theorem cap_limits : ∀ᶠ i in atTop, ∀ d : ℕ, v.book.Band i d →
    ∀ k : (channels (group i)).Class,
    Length (cap v.book i (v.book.tier i d) k) i d
      (factor v.book i (v.book.tier i d)*(channels (group i)).U k) := by
  filter_upwards [v.limits] with i h
  exact fun d hd => h (Layout.tier_spec hd)
end Kit
end Design
end
end Erdos1183.Growth
