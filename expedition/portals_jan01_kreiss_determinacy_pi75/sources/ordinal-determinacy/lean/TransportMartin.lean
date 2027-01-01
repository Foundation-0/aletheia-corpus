import SieveInventory
import TransportDegrees

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Real
open Cutoffs
local notation "Bin" => (natZ 2)

theorem transfer (h : Correct) (W : Z) : Sieve.D (Sieve.inside W) := by
  intro z d
  have m := zf_iff.mp z
  have a := (ad_iff m).mp d
  obtain ⟨v,r,_⟩ := Stronger.martin_part m a
  have g := iso m
  have b := binary m
  refine ⟨Bin,sequences W Bin,quotientSpace W,measure W,
    (two_iff m).mpr rfl,(words_iff m (natZ_mem m 2)).mpr rfl,classes m h,cones m h v,
    (measure_iff m).mpr (g.push m v),?_⟩
  intro I U w t
  have u := (measure_iff m).mp w
  have o := wellorderable m u t
  have s := ImageOf.comp m b.left (degree_image oracle_coding m) (g.onto m)
  have c := (r I U o u).1
  rw [←g.undo m v] at c
  refine ⟨equivalences m u (g.push m v)
    (to_binary m u (g.push m v) s (g.symm.via m u (g.push m v) s b.left c)),?_⟩
  intro K V k y
  obtain rfl := (ct_iff m b.right).mp k
  have n := (fine_iff m).mp y
  exact equivalences m u n.measure (fine m a u o n)

end Real


end
end SieveTransport
