import Door29.Targets

namespace Door25.Lower

def splitLCoeff (i u v : Fin 8) : Int := split (unit i) (unit v) u
def splitDCoeff (i u v : Fin 8) : Int := split (bar (unit i)) (unit v) u

def splitSumZ : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + splitSumZ (n := n) (fun i => f i.succ)

def splitDL (i j u v : Fin 8) : Int :=
  splitSumZ (fun k => splitDCoeff i u k * splitLCoeff j k v)

theorem split_unit_coeff : ∀ i j : Fin 8,
    splitLCoeff i j 0 = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

/-- Every coefficient of the polarized adjoint identity on basis vectors. -/
theorem split_clifford_coeff : ∀ i j u v : Fin 8,
    splitDL i j u v + splitDL j i u v =
      (if i = j then 1 else 0) * (2 * (if i.val < 4 then 1 else -1) *
      (if u = v then 1 else 0)) := by decide +kernel

end Door25.Lower
