def mashaU : Nat := 7
def mithqalU : Nat := 40
def dirshakamU : Nat := 6 * mashaU
def tolaU : Nat := 12 * mashaU

theorem dirshakam_mithqal_scaled (n : Nat) : n * 42 * 20 = n * 40 * 21 :=
  (Nat.mul_assoc n 42 20).trans (Nat.mul_assoc n 40 21).symm

theorem biruni_dirshakam_mithqal_ratio :
    20 * dirshakamU = 21 * mithqalU ∧
    21 = 20 + 1 ∧ 4 * 5 = 20 ∧
    2 * dirshakamU ≠ mithqalU ∧
    2 * dirshakamU = tolaU ∧
    dirshakamU = 42 := by
  decide

