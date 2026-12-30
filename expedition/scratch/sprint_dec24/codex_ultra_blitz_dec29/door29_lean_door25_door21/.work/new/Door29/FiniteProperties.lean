import Door29.FiniteRoots
import Door29.FiniteSquares
import Door29.Eval

/-! # Weyl-denominator hypotheses for the three E diagrams -/

namespace Door21.Torus

theorem den6 : DenData A6 P6 rho6 12 where
  top := rfl
  pos := pos6
  pair := pair6
  flip := flip6
  diag := diag6
  bound := e_bound (h := 12) flip6 pair6 diag6 symm6 pos6 high6
  dominant := e_dominant 6 (by simp [Valid]) rho6 pair6

theorem reach6 : ∀ r ∈ P6, ∃ i, Orbit (refl A6) (basis i) r :=
  den6.reachable descent6

theorem den7 : DenData A7 P7 rho7 18 where
  top := rfl
  pos := pos7
  pair := pair7
  flip := flip7
  diag := diag7
  bound := e_bound (h := 18) flip7 pair7 diag7 symm7 pos7 high7
  dominant := e_dominant 7 (by simp [Valid]) rho7 pair7

theorem reach7 : ∀ r ∈ P7, ∃ i, Orbit (refl A7) (basis i) r :=
  den7.reachable descent7

theorem den8 : DenData A8 P8 rho8 30 where
  top := rfl
  pos := pos8
  pair := pair8
  flip := flip8
  diag := diag8
  bound := e_bound (h := 30) flip8 pair8 diag8 symm8 pos8 high8
  dominant := e_dominant 8 (by simp [Valid]) rho8 pair8

theorem reach8 : ∀ r ∈ P8, ∃ i, Orbit (refl A8) (basis i) r :=
  den8.reachable descent8

end Door21.Torus
