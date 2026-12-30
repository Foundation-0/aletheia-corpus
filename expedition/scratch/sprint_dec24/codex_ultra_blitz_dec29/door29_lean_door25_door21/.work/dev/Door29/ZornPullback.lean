import Door29.SplitCoeffs

/-! # Lower bound in the stored Zorn basis and after scalar extension -/

namespace Door25.Lower



def P (u i : Fin 8) : Int := toZorn (unit i) u

def zornTensor (u v w : Fin 8) : Int := zorn (unit u) (unit v) w

def pullInputs (i j w : Fin 8) : Int :=
  splitSumZ fun u => P u i * splitSumZ (fun v => P v j * zornTensor u v w)

/-- Transform the two inputs by P and the output by its transpose.
The latter gives the factor of two on the right. -/
theorem zorn_pullback : ∀ i j k : Fin 8,
    (splitSumZ fun w => P w k * pullInputs i j w) = 2 * splitLCoeff i k j := by
  set_option maxHeartbeats 100000000 in
  set_option maxRecDepth 16384 in
  decide +kernel
end Door25.Lower
