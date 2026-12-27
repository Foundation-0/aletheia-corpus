module

public import MLC.RzL
public import MLC.WzK
public import MLC.WuG
public import MLC.WvR
public import MLC.WxJ
public import MLC.Wr5K

public section

/-! # The Mandelbrot set is locally connected -/

namespace MLC

/-- the wave argument -/
theorem waveBd : Wd.WaveBd := by
  refine Wv.waveBd_of (Wv.waveArcs_of ?_ ?_ ?_ ?_ ?_)
  · intros; apply Wv.overW; exact Wv.waveLem
  · intros; exact Wv.gapEx
  · intros; exact Wv.endPos
  · intros; exact Wr5.case1
  · intros; exact Wz.case2

/-- **The Mandelbrot set is locally connected.** -/
theorem mlc_unconditional : LocallyConnectedSpace M := Bus.mlc_of_wave waveBd

end MLC
