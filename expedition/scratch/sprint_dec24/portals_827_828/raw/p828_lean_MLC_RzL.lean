module

public import MLC.RzK
public import MLC.ReS
public import MLC.WdH
public import MLC.WdK
public import MLC.FlQ
public import MLC.CtY
public import MLC.NyB
public import MLC.LyTop2

public section

/-! # `Re.Deliver` and `PartB'`, without hypotheses, and what is left

* `deliver`, `partB'`: from `Rz.ArmsEx`, which is `Bus.arms_ex` (RzK);
* `dlfib_of_wave`: rigidity on the fibres from `Wd.WaveBd` alone;
* `mlc_of_wave`: `Wd.WaveBd → LocallyConnectedSpace M`. -/

namespace MLC.Bus

/-- **`Re.Deliver`** -/
theorem deliver : Re.Deliver := Rz.deliver_of_arms arms_ex

/-- **`PartB'`**: two parameters of the boundary in the same small copies, both with bounded widths, are equal -/
theorem partB' : PBw.PartB' := Re.partB'_of_deliver deliver

/-- the middle part with the one hypothesis that is left -/
theorem dlfib_of_wave (hW : Wd.WaveBd) (b : ℕ) : Wr.DLFib b := Wd.dlfib_of_middle Wd.growth Fl.stageEx Ct.countGoal_53 Nc.al hW partB' b

theorem mlc_of_wave (hW : Wd.WaveBd) : LocallyConnectedSpace M := mlc_of_rigid (dlfib_of_wave hW)

end MLC.Bus
