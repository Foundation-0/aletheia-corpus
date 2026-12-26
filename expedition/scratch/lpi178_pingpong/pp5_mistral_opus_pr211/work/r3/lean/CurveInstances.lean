import CurveCert

/-! Kernel-checked conic-model curve certificate instances.
Each theorem proves existence of a curve point whose digits are never written. -/

open Poly

/-- Conic-model certificate for `product`.
    Curve point has 25 bits; Pell chain has 4 steps. -/
def cert_product : CurveCert.CurveCert where
  G := [(1, 1, 0)]
  H := [(1, 0, 1)]
  K := [((-1), 0, 0), ((-3), 0, 2), (1, 2, 0)]
  q := [((-1), 0, 0), ((-2), 0, 2), (1, 2, 0)]
  a11 := 1
  a12 := 0
  b1 := 0
  a21 := 0
  a22 := 1
  b2 := 0
  D := 2
  N := 1
  pellCert := [
    { U := (1, 0), V := (0, 1), beta := (3, 2), d := 1, cuu := (3, 2), cuv := (4, 3), cvv := (6, 4), n := 1 },
    { U := (1, 0), V := (0, 1), beta := (1, 1), d := 1, cuu := (1, 1), cuv := (2, 1), cvv := (2, 2), n := (-1) },
    { U := (1, 0), V := (0, 1), beta := (1, 0), d := 1, cuu := (1, 0), cuv := (0, 1), cvv := (2, 0), n := 1 },
    { U := (1, 0), V := (0, 1), beta := (1, 0), d := 1, cuu := (1, 0), cuv := (0, 1), cvv := (2, 0), n := 1 }
  ]

theorem curve_product_exists : ∃ x y : Int, Poly.eval [(1, 0, 0), (5, 0, 2), (6, 0, 4), ((-2), 2, 0), ((-5), 2, 2), (1, 4, 0)] x y = 0 :=
  CurveCert.exists_curve_point_of_verify [(1, 0, 0), (5, 0, 2), (6, 0, 4), ((-2), 2, 0), ((-5), 2, 2), (1, 4, 0)] cert_product (by decide)

/-- Conic-model certificate for `linear`.
    Curve point has 26 bits; Pell chain has 4 steps. -/
def cert_linear : CurveCert.CurveCert where
  G := [(1, 0, 1), (1, 1, 0)]
  H := [((-1), 0, 1), (1, 1, 0)]
  K := [((-4), 0, 0)]
  q := [((-1), 0, 0), ((-2), 0, 2), (1, 2, 0)]
  a11 := 1
  a12 := 0
  b1 := 0
  a21 := 0
  a22 := 1
  b2 := 0
  D := 2
  N := 1
  pellCert := [
    { U := (1, 0), V := (0, 1), beta := (3, 2), d := 1, cuu := (3, 2), cuv := (4, 3), cvv := (6, 4), n := 1 },
    { U := (1, 0), V := (0, 1), beta := (1, 1), d := 1, cuu := (1, 1), cuv := (2, 1), cvv := (2, 2), n := (-1) },
    { U := (1, 0), V := (0, 1), beta := (1, 0), d := 1, cuu := (1, 0), cuv := (0, 1), cvv := (2, 0), n := 1 },
    { U := (1, 0), V := (0, 1), beta := (1, 0), d := 1, cuu := (1, 0), cuv := (0, 1), cvv := (2, 0), n := 1 }
  ]

theorem curve_linear_exists : ∃ x y : Int, Poly.eval [(4, 0, 0), (1, 0, 2), ((-6), 1, 1), (1, 2, 0)] x y = 0 :=
  CurveCert.exists_curve_point_of_verify [(4, 0, 0), (1, 0, 2), ((-6), 1, 1), (1, 2, 0)] cert_linear (by decide)

/-- Conic-model certificate for `bigD`.
    Curve point has 3995 bits; Pell chain has 9 steps. -/
def cert_bigD : CurveCert.CurveCert where
  G := [(1, 1, 0)]
  H := [(1, 0, 1)]
  K := [((-1), 0, 0), ((-1000034), 0, 2), (1, 2, 0)]
  q := [((-1), 0, 0), ((-1000033), 0, 2), (1, 2, 0)]
  a11 := 1
  a12 := 0
  b1 := 0
  a21 := 0
  a22 := 1
  b2 := 0
  D := 1000033
  N := 1
  pellCert := [
    { U := (33, 0), V := (10, 1), beta := (1000, 1), d := 1, cuu := (30, 1), cuv := (30001, 1000), cvv := (30000990, 1000033), n := (-33) },
    { U := (249, 0), V := (7, 1), beta := (84003, 84), d := 1089, cuu := (335, 84), cuv := (10253, 2571), cvv := (313815, 78688), n := 249 },
    { U := (277, 0), V := (150, 1), beta := (162950, 163), d := 62001, cuu := (500, 163), cuv := (2023, 659), cvv := (8178, 2666), n := (-277) },
    { U := (333, 0), V := (275, 1), beta := (82157, 82), d := 76729, cuu := (179, 82), cuv := (741, 341), cvv := (3083, 1414), n := 333 },
    { U := (488, 0), V := (355, 1), beta := (360931, 361), d := 110889, cuu := (477, 361), cuv := (1827, 1382), cvv := (6994, 5292), n := (-488) },
    { U := (72, 0), V := (67, 1), beta := (824024, 824), d := 238144, cuu := (10678, 824), cuv := (29649, 2288), cvv := (82326, 6353), n := 72 },
    { U := (792, 0), V := (725, 1), beta := (4484, 4), d := 5184, cuu := (2, 4), cuv := (15, 66), cvv := (412, 891), n := 792 },
    { U := (1, 0), V := (0, 1), beta := (410006, 410), d := 627264, cuu := (410006, 410), cuv := (893015, 893), cvv := (1945032, 1945), n := (-1) },
    { U := (1, 0), V := (0, 1), beta := (1, 0), d := 1, cuu := (1, 0), cuv := (0, 1), cvv := (1000033, 0), n := 1 }
  ]

theorem curve_bigD_exists : ∃ x y : Int, Poly.eval [(1, 0, 0), (2000067, 0, 2), (1000067001122, 0, 4), ((-2), 2, 0), ((-2000067), 2, 2), (1, 4, 0)] x y = 0 :=
  CurveCert.exists_curve_point_of_verify [(1, 0, 0), (2000067, 0, 2), (1000067001122, 0, 4), ((-2), 2, 0), ((-2000067), 2, 2), (1, 4, 0)] cert_bigD (by decide)
