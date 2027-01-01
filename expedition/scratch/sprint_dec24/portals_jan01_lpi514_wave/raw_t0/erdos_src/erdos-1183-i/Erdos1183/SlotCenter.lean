import Erdos1183.MainTrack
import Erdos1183.EdgeCenter

/-! Compatibility of the slow main and auxiliary observations. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {b : Choice p} {M D X Y q L B C : ℤ} {e f v : Edge M}

structure Regular (b : Choice p) (M q L B C : ℤ) : Prop extends Tame b M q L B C where
  sep : Edge.Separated (radix p) q M B C

theorem pass_aux (hp : 0 < B) (he : aux b B e.u = aux b B e.v) :
    e.pass (radix p) (phaseNum b) B :=
  ⟨delta_bound hp (congrArg Prod.fst he),delta_bound hp (congrArg Prod.snd he)⟩

theorem Regular.common (H : Regular b M q L B C)
    (ha : e.Fits D X Y) (hb : f.Fits D X Y) (hc : v.Fits D X Y)
    (he : aux b B e.u = aux b B e.v) (hf : aux b B f.u = aux b B f.v)
    (hv : main b L B C v.u = main b L B C v.v)
    (hg : ¬ (radix p : ℤ) ∣ v.g) : e.c = f.c := by
  have hl := smallVector_rep H.prime b v.u v.v
  have hn := hl.nonzero H.prime H.inj hg
  exact Edge.common_center H.clear ha hb hc (pass_aux H.bpos he) (pass_aux H.bpos hf)
    (delta_bound H.bpos (same_phase hv)) (hl.phase H.prime) H.sep
    (sq_lower H.upper (by have := H.qpos; omega) hn) (H.smallValue hv)

theorem Regular.no_three (H : Regular b M q L B C)
    (hc : v.Fits D X Y)
    (hv : main b L B C v.u = main b L B C v.v)
    (hg : ¬ (radix p : ℤ) ∣ v.g)
    {r t u : ℤ} (hr : 0 ≤ r) (ht : r < t) (hu : t < u) (hm : u ≤ M)
    (he : aux b B ((X+r*Y)/D) = aux b B ((X+t*Y)/D))
    (hf : aux b B ((X+t*Y)/D) = aux b B ((X+u*Y)/D)) : False := by
  have heq := H.common (Edge.fits_floor hc.dpos hr ht (hu.le.trans hm))
    (Edge.fits_floor hc.dpos (hr.trans ht.le) hu hm) hc he.symm hf.symm hv hg
  change t+r=u+t at heq
  omega

end
end Erdos1183.Slot
