import SieveInventory
import TransportHierarchy

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

open Expanded MitchellChoice MitchellChoice.Descent Iteration
variable {D K : Z} {Ω : Cardinal.{0}}

theorem fullPair (j : Integration.Joint Ω D K W) (big : UnboundedExtendibles D)
    {a : Actual D W G} (z : Outside a) : FullPair W D := by
  have b := unbounded j.zfc.1 j.exteriorLarge
  have ax := zf_iff.mpr j.zf
  have dc := (dc_iff j.zf).mpr j.dc
  have ta := (ta_iff j.zf).mpr j.ta
  have u := (ua_iff j.zf).mpr z.change.1
  have no : ¬ Sieve.UA (Sieve.inside W) := fun t => z.change.2.2.1 ((ua_iff j.zfc.1).mp t)
  exact ⟨⟨b,(sequenceGames j).2,inner j,ax,dc,ta,unbounded j.zf big,(sequenceGames j).1,
      lists j,winners j,u,(orders j.zf j.dc j.ta).1,unique j.zf j.dc j.ta,
      classTower D ax dc ta,no,many j z⟩,
    ⟨b,(odGames j).2,inner j,ax,dc,(odGames j).1,lists j,commonWin j⟩,
    patterns z,words D,bare D⟩


end
end SieveTransport
