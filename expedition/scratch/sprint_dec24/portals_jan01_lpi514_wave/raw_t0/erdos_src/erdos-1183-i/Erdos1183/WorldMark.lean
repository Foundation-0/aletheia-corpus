import Erdos1183.WorldName

/-! Main deficiency implies activation, even on a shortened row.
The selected witness is a function of the main word alone. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
namespace Ray
variable {r q : Ray}
open Auxiliary

def Deficient (r : Ray) (P : World) :=
  ((range r.n).image (main P r.i r)).card + Kit.defect r.i ≤ r.n

def witness (r : Ray) (P : World) :=
  pick (range r.n) (main P r.i r) (Kit.defect r.i)

theorem Deficient.picked_sites (h : r.Deficient P) :
    Witness (range r.n) (r.witness P) (main P r.i r) (Kit.defect r.i) :=
  picked (by rw [card_range]; exact h)

theorem Deficient.mark (h : r.Deficient P) (hr : r.Fits P S) : Mark r.i := by
  by_contra hm
  have hx : Set.InjOn (main P r.i r) ↑(range r.n) := by
    intro j hj k hk he
    by_contra hn
    have ha := (mem_range.mp hj).le.trans hr.bound
    have hb := (mem_range.mp hk).le.trans hr.bound
    rw [main_at ha,main_at hb] at he
    exact hm (hr.alias_mark hn ha hb he)
  unfold Deficient Kit.defect at h
  rw [card_image_of_injOn hx,card_range] at h
  have := stretch_pos r.i
  omega
end Ray
end World
end
end Erdos1183
