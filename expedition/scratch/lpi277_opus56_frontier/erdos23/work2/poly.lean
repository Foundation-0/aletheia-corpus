/-- Round 1 curve polynomial, integer Bernstein coefficients (scaled by 4064256). -/
def coCurveCLeft : List Int := [0, -4608, -3356, -2772, -2799]
theorem nonposCurveCLeft (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : bern coCurveCLeft x y ≤ 0 :=
  bern_nonpos _ x y hx hy (by decide)

/-- Round 1 curve polynomial, integer Bernstein coefficients (scaled by 4064256). -/
def coCurveCRight : List Int := [-2799, -19620, -53900, -65120, -26816]
theorem nonposCurveCRight (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : bern coCurveCRight x y ≤ 0 :=
  bern_nonpos _ x y hx hy (by decide)

/-- Round 1 curve polynomial, integer Bernstein coefficients (scaled by 189035532). -/
def coCurveB : List Int := [-6561, -7703343, -27951156, -46888758, -54223750, -61424447, -62892207, -40661147, -12363586, -994863]
theorem nonposCurveB (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : bern coCurveB x y ≤ 0 :=
  bern_nonpos _ x y hx hy (by decide)

/-- The five numerical comparisons of Theorem 3, denominators cleared. -/
theorem theorem3_numerics : (88704 : Int) < 91125 ∧ (4724 : Int) < 4725 ∧ (174375217 : Int) < 175617000 ∧ (2875 : Int) < 2964 ∧ (219 : Int) < 416 := by decide

/-- Theorem B's threshold exceeds sixty times the Round 1 threshold `(7/500)^3`. -/
theorem threshold_gain : 60 * 7 ^ 3 * 6000 < (500 ^ 3 : Nat) := by decide
