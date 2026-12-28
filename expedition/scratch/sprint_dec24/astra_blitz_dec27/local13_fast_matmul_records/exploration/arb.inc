private theorem consEq {a b : Int} {xs ys : List Int} (l : a = b) (r : xs = ys) : a :: xs = b :: ys := by rw [l,r]

-- A direct expansion of the executable circuit for arbitrary entries.
-- Each change of goal uses definitional equality.
theorem multiply (x y : Input) :
    execute (List.ofFn x) (List.ofFn y) = (List.range 16).map (standard x y) := by
  refine consEq ?_ ?_
  · change ((-((x 0) * (y 0)) + (-(x 2) * (y 2))) + (-(x 1) * (y 1))) =
      (0 : Int) * (0 : Int) + (x 0) * -(y 0) + (x 1) * -(y 1) + (x 2) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + ((-(x 2) + (x 1)) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 4)))) + (-(x 1) * (((y 5) + (y 4)) + (y 0)))) =
      (0 : Int) * (y 0) + (x 0) * (0 : Int) + (x 1) * -(y 3) + (x 2) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change (((-(-(x 5) + (x 2)) + (x 0)) * (y 3)) + (-((-(x 5) + (x 2)) * -(-(y 5) + (y 3))) + (-(x 5) * (y 5)))) =
      (0 : Int) * (y 1) + (x 0) * (y 3) + (x 1) * (0 : Int) + (x 2) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(-(x 5) + (x 1)) + (x 0)) * (y 4)) + (((-(x 5) + (x 1)) * ((y 5) + (y 4))) + -(-(x 5) * (y 5)))) =
      (0 : Int) * (y 2) + (x 0) * (y 4) + (x 1) * (y 5) + (x 2) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change (((((-(x 4) + (x 2)) + -(x 3)) * (((-(-(y 5) + (y 3)) + (y 0)) + (y 2)) + (y 1))) + ((-(x 2) * (y 2)) + ((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))))) + (-(-(x 4) + (x 2)) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 1)))) =
      -(x 0) * (0 : Int) + (0 : Int) * -(y 0) + (x 3) * -(y 1) + (x 4) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((-((x 0) * (y 0)) + (-(x 3) * (y 3))) + (-(x 4) * (y 4))) =
      -(x 0) * (y 0) + (0 : Int) * (0 : Int) + (x 3) * -(y 3) + (x 4) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change ((-(x 4) * (((y 1) + (y 0)) + (y 5))) + ((-(-(x 4) + (x 0)) * ((y 1) + (y 0))) + ((x 0) * (y 0)))) =
      -(x 0) * (y 1) + (0 : Int) * (y 3) + (x 3) * (0 : Int) + (x 4) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(((x 5) + (x 3)) + (x 0)) * (y 2)) + (-(x 5) * (y 5))) + -(-((x 5) + (x 3)) * ((y 5) + (y 2)))) =
      -(x 0) * (y 2) + (0 : Int) * (y 4) + (x 3) * (y 5) + (x 4) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change ((((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))) + (-(-(x 5) * (y 5)) + -(-(x 3) * (y 3)))) + (-((x 5) + (x 3)) * ((y 5) + (y 2)))) =
      -(x 1) * (0 : Int) + -(x 3) * -(y 0) + (0 : Int) * -(y 1) + (x 5) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((((-(x 5) + (x 1)) * ((y 5) + (y 4))) + -(-(x 5) * (y 5))) + (-(x 1) * (((y 5) + (y 4)) + (y 0)))) =
      -(x 1) * (y 0) + -(x 3) * (0 : Int) + (0 : Int) * -(y 3) + (x 5) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change (-(-(-(x 5) * (y 5)) + -(-(x 3) * (y 3))) + (-(x 1) * (y 1))) =
      -(x 1) * (y 1) + -(x 3) * (y 3) + (0 : Int) * (0 : Int) + (x 5) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-((-(x 2) + (x 1)) + (x 3)) * (((-(-(y 5) + (y 3)) + (y 0)) + (y 2)) + (y 4))) + ((-(x 2) * (y 2)) + ((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))))) + ((-(x 2) + (x 1)) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 4)))) =
      -(x 1) * (y 2) + -(x 3) * (y 4) + (0 : Int) * (y 5) + (x 5) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change ((((-(x 4) + (x 0)) + (x 5)) * (y 1)) + ((-(-(x 4) + (x 0)) * ((y 1) + (y 0))) + ((x 0) * (y 0)))) =
      -(x 2) * (0 : Int) + -(x 4) * -(y 0) + -(x 5) * -(y 1) + (0 : Int) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change (-((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + -(-((-(x 5) + (x 2)) * -(-(y 5) + (y 3))) + (-(x 5) * (y 5)))) =
      -(x 2) * (y 0) + -(x 4) * (0 : Int) + -(x 5) * -(y 3) + (0 : Int) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change ((((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + (-(x 4) * (((y 1) + (y 0)) + (y 5)))) + (-(-(x 4) + (x 2)) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 1)))) =
      -(x 2) * (y 1) + -(x 4) * (y 3) + -(x 5) * (0 : Int) + (0 : Int) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(x 5) * (y 5)) + (-(x 2) * (y 2))) + (-(x 4) * (y 4))) =
      -(x 2) * (y 2) + -(x 4) * (y 4) + -(x 5) * (y 5) + (0 : Int) * (0 : Int)
    grind
  rfl
