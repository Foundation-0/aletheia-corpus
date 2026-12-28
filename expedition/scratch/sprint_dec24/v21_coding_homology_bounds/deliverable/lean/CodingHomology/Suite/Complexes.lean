import CodingHomology.Reader
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

def good_complex_steane : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1)]

theorem good_complex_steane_verdict : verdict good_complex_steane = .accepted := by decide +kernel

def good_distance_steane : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem good_distance_steane_verdict : verdict good_distance_steane = .accepted := by decide +kernel

def good_complex_shor : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 1, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 1, 1, 1,
    1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1,
    1]]), ("dimension", .int 1)]

theorem good_complex_shor_verdict : verdict good_complex_shor = .accepted := by decide +kernel

def good_distance_shor : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 1, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 1, 1, 1,
    1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1,
    1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 0, 1,
    0, 0, 1, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0, 0, 0])]

theorem good_distance_shor_verdict : verdict good_distance_shor = .accepted := by decide +kernel

def good_complex_four_two_two : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 1, 1, 1]]), ("Z", .list [cells [1, 1, 1, 1]]),
    ("dimension", .int 2)]

theorem good_complex_four_two_two_verdict : verdict good_complex_four_two_two = .accepted := by decide +kernel

def good_distance_four_two_two : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 1, 1, 1]]), ("Z", .list [cells [1, 1, 1, 1]]),
    ("dimension", .int 2), ("cycleDistance", .int 2), ("cocycleDistance", .int 2), ("cycle", cells [1, 1, 0, 0]),
    ("cocycle", cells [1, 1, 0, 0])]

theorem good_distance_four_two_two_verdict : verdict good_distance_four_two_two = .accepted := by decide +kernel

def good_complex_torus_2 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0],
    cells [1, 0, 1, 0, 0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0],
    cells [1, 1, 0, 0, 0, 1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension",
    .int 2)]

theorem good_complex_torus_2_verdict : verdict good_complex_torus_2 = .accepted := by decide +kernel

def good_distance_torus_2 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0],
    cells [1, 0, 1, 0, 0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0],
    cells [1, 1, 0, 0, 0, 1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension",
    .int 2), ("cycleDistance", .int 2), ("cocycleDistance", .int 2), ("cycle", cells [1, 0, 1, 0, 0, 0, 0, 0]),
    ("cocycle", cells [1, 1, 0, 0, 0, 0, 0, 0])]

theorem good_distance_torus_2_verdict : verdict good_distance_torus_2 = .accepted := by decide +kernel

def good_complex_torus_3 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("dimension", .int 2)]

theorem good_complex_torus_3_verdict : verdict good_complex_torus_3 = .accepted := by decide +kernel

def good_distance_torus_3 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("dimension", .int 2), ("cycleDistance", .int 3),
    ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("cocycle",
    cells [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_distance_torus_3_verdict : verdict good_distance_torus_3 = .accepted := by decide +kernel

def good_complex_planar_3 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 0, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    1, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]]), ("Z",
    .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0,
    0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]]), ("dimension", .int 1)]

theorem good_complex_planar_3_verdict : verdict good_complex_planar_3 = .accepted := by decide +kernel

def good_distance_planar_3 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 0, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    1, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]]), ("Z",
    .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0,
    0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]]), ("dimension", .int 1), ("cycleDistance",
    .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]), ("cocycle",
    cells [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_distance_planar_3_verdict : verdict good_distance_planar_3 = .accepted := by decide +kernel

def good_complex_rectangle : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 0, 0, 1, 0], cells [0, 1, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 1, 0, 1, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 0, 1]]), ("dimension", .int 1)]

theorem good_complex_rectangle_verdict : verdict good_complex_rectangle = .accepted := by decide +kernel

def good_distance_rectangle : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 0, 0, 1, 0], cells [0, 1, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 1, 0, 1, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 0, 1]]), ("dimension", .int 1), ("cycleDistance",
    .int 3), ("cocycleDistance", .int 2), ("cycle", cells [1, 0, 1, 0, 1, 0, 0, 0]), ("cocycle", cells [1, 1, 0, 0,
    0, 0, 0, 0])]

theorem good_distance_rectangle_verdict : verdict good_distance_rectangle = .accepted := by decide +kernel

def good_complex_hamming_path : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
    0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]]), ("dimension", .int 4)]

theorem good_complex_hamming_path_verdict : verdict good_complex_hamming_path = .accepted := by decide +kernel

def good_distance_hamming_path : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    0, 1, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
    0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]]), ("dimension", .int 4),
    ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_distance_hamming_path_verdict : verdict good_distance_hamming_path = .accepted := by decide +kernel

def good_complex_hamming_ring : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0,
    0, 0, 0, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]]), ("dimension", .int 4)]

theorem good_complex_hamming_ring_verdict : verdict good_complex_hamming_ring = .accepted := by decide +kernel

def good_complex_exact : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 1, 1]]), ("Z", .list [cells [1, 1, 0], cells [0, 1, 1]]),
    ("dimension", .int 0)]

theorem good_complex_exact_verdict : verdict good_complex_exact = .accepted := by decide +kernel

def good_nontrivial_steane_all : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("cycle", cells [1, 1, 1, 1, 1, 1, 1])]

theorem good_nontrivial_steane_all_verdict : verdict good_nontrivial_steane_all = .accepted := by decide +kernel

def good_nontrivial_shor_column : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 1, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 1, 1, 1,
    1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1,
    1]]), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0])]

theorem good_nontrivial_shor_column_verdict : verdict good_nontrivial_shor_column = .accepted := by decide +kernel

def good_nontrivial_torus_3_loop : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0])]

theorem good_nontrivial_torus_3_loop_verdict : verdict good_nontrivial_torus_3_loop = .accepted := by decide +kernel

def good_nontrivial_torus_3_other : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    1, 0, 0, 0, 0, 0, 0])]

theorem good_nontrivial_torus_3_other_verdict : verdict good_nontrivial_torus_3_other = .accepted := by decide +kernel

def good_nontrivial_torus_3_diagonal : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1,
    1, 0, 0, 0, 0, 0, 0])]

theorem good_nontrivial_torus_3_diagonal_verdict : verdict good_nontrivial_torus_3_diagonal = .accepted := by decide +kernel

def good_nontrivial_torus_3_moved : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1,
    0, 0, 1, 0, 1, 0, 0])]

theorem good_nontrivial_torus_3_moved_verdict : verdict good_nontrivial_torus_3_moved = .accepted := by decide +kernel

def good_filling_two_squares : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("vector", cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    1, 0]), ("filling", cells [1, 1, 0, 0, 0, 0, 0, 0, 0])]

theorem good_filling_two_squares_verdict : verdict good_filling_two_squares = .accepted := by decide +kernel

def good_filling_all_squares : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("vector", cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0]), ("filling", cells [1, 1, 1, 1, 1, 1, 1, 1, 1])]

theorem good_filling_all_squares_verdict : verdict good_filling_all_squares = .accepted := by decide +kernel

def good_filling_steane_word : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("vector", cells [1, 0, 1, 1, 0, 1, 0]), ("filling", cells [1, 0, 1])]

theorem good_filling_steane_word_verdict : verdict good_filling_steane_word = .accepted := by decide +kernel

def good_filling_shor_pair : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("vector", cells [1, 0, 1, 0, 0, 0, 0, 0, 0]), ("filling", cells [1, 1, 0,
    0, 0, 0])]

theorem good_filling_shor_pair_verdict : verdict good_filling_shor_pair = .accepted := by decide +kernel

def good_basis_torus_2 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0],
    cells [1, 0, 1, 0, 0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0],
    cells [1, 1, 0, 0, 0, 1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("cycles",
    .list [cells [1, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0]])]

theorem good_basis_torus_2_verdict : verdict good_basis_torus_2 = .accepted := by decide +kernel

def good_basis_torus_3 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0,
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycles", .list [cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]])]

theorem good_basis_torus_3_verdict : verdict good_basis_torus_3 = .accepted := by decide +kernel

def good_basis_steane : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0,
    0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1,
    1]]), ("cycles", .list [cells [1, 1, 1, 1, 1, 1, 1]])]

theorem good_basis_steane_verdict : verdict good_basis_steane = .accepted := by decide +kernel

def good_basis_shor : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 1, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 1, 1, 1, 1]]),
    ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0,
    0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1]]),
    ("cycles", .list [cells [1, 0, 0, 1, 0, 0, 1, 0, 0]])]

theorem good_basis_shor_verdict : verdict good_basis_shor = .accepted := by decide +kernel

def good_basis_four_two_two : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 1, 1, 1]]), ("Z", .list [cells [1, 1, 1, 1]]), ("cycles",
    .list [cells [1, 1, 0, 0], cells [1, 0, 1, 0]])]

theorem good_basis_four_two_two_verdict : verdict good_basis_four_two_two = .accepted := by decide +kernel

def good_basis_hamming_path : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
    0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]]), ("cycles",
    .list [cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], cells [1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]])]

theorem good_basis_hamming_path_verdict : verdict good_basis_hamming_path = .accepted := by decide +kernel

def good_clash_shifted_hamming : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0,
    0, 1, 1, 1, 1]]), ("Z", .list [cells [0, 1, 0, 1, 0, 1, 1], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 1, 1, 1,
    0]]), ("row", .int 0), ("other", .int 0)]

theorem good_clash_shifted_hamming_verdict : verdict good_clash_shifted_hamming = .accepted := by decide +kernel

def good_clash_one_place : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1]]), ("Z", .list [cells [1]]), ("row", .int 0), ("other",
    .int 0)]

theorem good_clash_one_place_verdict : verdict good_clash_one_place = .accepted := by decide +kernel

def good_clash_odd_weight : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1, 1, 1]]), ("Z", .list [cells [1, 1, 1]]), ("row", .int 0),
    ("other", .int 0)]

theorem good_clash_odd_weight_verdict : verdict good_clash_odd_weight = .accepted := by decide +kernel

def good_clash_last_rows : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1, 0],
    cells [0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1, 0],
    cells [0, 0, 0, 1, 1]]), ("row", .int 3), ("other", .int 2)]

theorem good_clash_last_rows_verdict : verdict good_clash_last_rows = .accepted := by decide +kernel

def good_product_torus_2 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1], cells [1, 1]]), ("second", .list [cells [1, 1],
    cells [1, 1]]), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0], cells [1, 0, 1, 0,
    0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0], cells [1, 1, 0, 0, 0,
    1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension", .int 2)]

theorem good_product_torus_2_verdict : verdict good_product_torus_2 = .accepted := by decide +kernel

def good_product_torus_3 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1, 0], cells [0, 1, 1], cells [1, 0, 1]]), ("second",
    .list [cells [1, 1, 0], cells [0, 1, 1], cells [1, 0, 1]]), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("dimension", .int 2)]

theorem good_product_torus_3_verdict : verdict good_product_torus_3 = .accepted := by decide +kernel

def good_product_planar_3 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1, 0], cells [0, 1, 1]]), ("second", .list [cells [1,
    1, 0], cells [0, 1, 1]]), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 0, 0, 1, 0, 0,
    0, 0, 1, 1, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]]), ("Z",
    .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0,
    0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]]), ("dimension", .int 1)]

theorem good_product_planar_3_verdict : verdict good_product_planar_3 = .accepted := by decide +kernel

def good_product_hamming_path : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("second", .list [cells [1, 1, 0], cells [0, 1, 1]]), ("X", .list [cells [1, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
    cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]]), ("Z",
    .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    1, 0, 1, 0, 1]]), ("dimension", .int 4)]

theorem good_product_hamming_path_verdict : verdict good_product_hamming_path = .accepted := by decide +kernel

def good_product_hamming_ring : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("second", .list [cells [1, 1, 0], cells [0, 1, 1], cells [1, 0, 1]]), ("X",
    .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1,
    1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z",
    .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], cells [1, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]]), ("dimension", .int 4)]

theorem good_product_hamming_ring_verdict : verdict good_product_hamming_ring = .accepted := by decide +kernel

def good_product_ones : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1]]), ("second", .list [cells [1]]), ("X",
    .list [cells [1, 1]]), ("Z", .list [cells [1, 1]]), ("dimension", .int 0)]

theorem good_product_ones_verdict : verdict good_product_ones = .accepted := by decide +kernel

def good_product_zero_factor : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [0, 0]]), ("second", .list [cells [1, 0, 1], cells [1, 0,
    1]]), ("X", .list [cells [0, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1]]), ("Z", .list [cells [1, 0, 1, 0, 0, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0,
    0], cells [0, 0, 0, 1, 0, 1, 0, 0]]), ("dimension", .int 5)]

theorem good_product_zero_factor_verdict : verdict good_product_zero_factor = .accepted := by decide +kernel

def bad_complex_01 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 0)]

theorem bad_complex_01_verdict : verdict bad_complex_01 = .rejected [.homologyMismatch] := by decide +kernel

def bad_complex_02 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [0, 1, 0, 1, 0, 1, 1], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 1, 1,
    1, 0]]), ("dimension", .int 1)]

theorem bad_complex_02_verdict : verdict bad_complex_02 = .rejected [.notComplex] := by decide +kernel

def bad_complex_03 : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 0, 0, 0, 0, 0]]), ("dimension", .int 1)]

theorem bad_complex_03_verdict : verdict bad_complex_03 = .rejected [.notComplex, .homologyMismatch] := by decide +kernel

def bad_distance_01 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [1, 0, 0, 1, 1,
    1, 0]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 0, 0, 0, 0, 1, 1])]

theorem bad_distance_01_verdict : verdict bad_distance_01 = .rejected [.notComplex, .lighterCocycle] := by decide +kernel

def bad_distance_02 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 2), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_02_verdict : verdict bad_distance_02 = .rejected [.homologyMismatch] := by decide +kernel

def bad_distance_03 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 4), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_03_verdict : verdict bad_distance_03 = .rejected [.lighterCycle, .cycleWeight] := by decide +kernel

def bad_distance_04 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 4), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_04_verdict : verdict bad_distance_04 = .rejected [.lighterCocycle, .cocycleWeight] := by decide +kernel

def bad_distance_05 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    1, 1, 1, 1]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_05_verdict : verdict bad_distance_05 = .rejected [.cycleWeight] := by decide +kernel

def bad_distance_06 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 2), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_06_verdict : verdict bad_distance_06 = .rejected [.cocycleWeight] := by decide +kernel

def bad_distance_07 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 0,
    1, 0, 0, 0]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_07_verdict : verdict bad_distance_07 = .rejected [.notCycle] := by decide +kernel

def bad_distance_08 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [1, 1, 0, 1, 0, 0, 0])]

theorem bad_distance_08_verdict : verdict bad_distance_08 = .rejected [.notCocycle] := by decide +kernel

def bad_distance_09 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 1,
    0, 1, 0, 1]), ("cocycle", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_distance_09_verdict : verdict bad_distance_09 = .rejected [.trivialCycle, .cycleWeight] := by decide +kernel

def bad_distance_10 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1,
    1, 1]]), ("dimension", .int 1), ("cycleDistance", .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 1, 1,
    0, 0, 0, 0]), ("cocycle", cells [0, 0, 0, 1, 1, 1, 1])]

theorem bad_distance_10_verdict : verdict bad_distance_10 = .rejected [.trivialCocycle, .cocycleWeight] := by decide +kernel

def bad_distance_11 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0],
    cells [1, 0, 1, 0, 0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0],
    cells [1, 1, 0, 0, 0, 1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension",
    .int 2), ("cycleDistance", .int 0), ("cocycleDistance", .int 2), ("cycle", cells [0, 0, 0, 0, 0, 0, 0, 0]),
    ("cocycle", cells [1, 1, 0, 0, 0, 0, 0, 0])]

theorem bad_distance_11_verdict : verdict bad_distance_11 = .rejected [.trivialCycle] := by decide +kernel

def bad_distance_12 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0],
    cells [1, 0, 1, 0, 0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0],
    cells [1, 1, 0, 0, 0, 1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension",
    .int 2), ("cycleDistance", .int 2), ("cocycleDistance", .int 0), ("cycle", cells [1, 0, 1, 0, 0, 0, 0, 0]),
    ("cocycle", cells [0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_distance_12_verdict : verdict bad_distance_12 = .rejected [.trivialCocycle] := by decide +kernel

def bad_distance_13 : Raw :=
  .obj [("kind", .text "distance"), ("X", .list [cells [1, 0, 1, 0, 0, 0, 1, 0], cells [0, 1, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 1, 0, 1, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 0, 1]]), ("dimension", .int 1), ("cycleDistance",
    .int 3), ("cocycleDistance", .int 3), ("cycle", cells [1, 0, 1, 0, 1, 0, 0, 0]), ("cocycle", cells [1, 1, 0, 0,
    0, 0, 0, 0])]

theorem bad_distance_13_verdict : verdict bad_distance_13 = .rejected [.lighterCocycle, .cocycleWeight] := by decide +kernel

def bad_nontrivial_01 : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 1, 1, 0])]

theorem bad_nontrivial_01_verdict : verdict bad_nontrivial_01 = .rejected [.trivialCycle] := by decide +kernel

def bad_nontrivial_02 : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycle", cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0])]

theorem bad_nontrivial_02_verdict : verdict bad_nontrivial_02 = .rejected [.notCycle] := by decide +kernel

def bad_nontrivial_03 : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 1, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 1, 1, 1,
    1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 1,
    1]]), ("cycle", cells [1, 0, 1, 0, 0, 0, 0, 0, 0])]

theorem bad_nontrivial_03_verdict : verdict bad_nontrivial_03 = .rejected [.trivialCycle] := by decide +kernel

def bad_nontrivial_04 : Raw :=
  .obj [("kind", .text "nontrivial"), ("X", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0]]), ("Z", .list [cells [1, 1, 0,
    0, 0, 0, 0, 0, 0]]), ("cycle", cells [1, 1, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_nontrivial_04_verdict : verdict bad_nontrivial_04 = .rejected [.notCycle, .trivialCycle] := by decide +kernel

def bad_filling_01 : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("vector", cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    1, 0]), ("filling", cells [1, 1, 1, 0, 0, 0, 0, 0, 0])]

theorem bad_filling_01_verdict : verdict bad_filling_01 = .rejected [.fillingMismatch] := by decide +kernel

def bad_filling_02 : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("vector", cells [1, 0, 1, 1, 0, 1, 1]), ("filling", cells [1, 0, 1])]

theorem bad_filling_02_verdict : verdict bad_filling_02 = .rejected [.fillingMismatch] := by decide +kernel

def bad_basis_01 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0,
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycles", .list [cells [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]])]

theorem bad_basis_01_verdict : verdict bad_basis_01 = .rejected [.notCycle] := by decide +kernel

def bad_basis_02 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0,
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycles", .list [cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]])]

theorem bad_basis_02_verdict : verdict bad_basis_02 = .rejected [.notGenerating] := by decide +kernel

def bad_basis_03 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0,
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycles", .list [cells [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], cells [1, 0, 0, 1, 0, 0, 1, 0, 0,
    1, 1, 1, 0, 0, 0, 0, 0, 0]])]

theorem bad_basis_03_verdict : verdict bad_basis_03 = .rejected [.notIndependent] := by decide +kernel

def bad_basis_04 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0,
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]), ("cycles", .list [cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 1, 1, 0]])]

theorem bad_basis_04_verdict : verdict bad_basis_04 = .rejected [.notIndependent, .notGenerating] := by decide +kernel

def bad_basis_05 : Raw :=
  .obj [("kind", .text "basis"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0,
    0, 1, 1, 1, 1]]), ("Z", .list [cells [0, 1, 0, 1, 0, 1, 1], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 1, 1, 1,
    0]]), ("cycles", .list [cells [1, 1, 1, 1, 1, 1, 1]])]

theorem bad_basis_05_verdict : verdict bad_basis_05 = .rejected [.notComplex] := by decide +kernel

def bad_clash_01 : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0,
    0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1,
    1]]), ("row", .int 0), ("other", .int 0)]

theorem bad_clash_01_verdict : verdict bad_clash_01 = .rejected [.rowsCommute] := by decide +kernel

def bad_clash_02 : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0,
    0, 1, 1, 1, 1]]), ("Z", .list [cells [0, 1, 0, 1, 0, 1, 1], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 1, 1, 1,
    0]]), ("row", .int 3), ("other", .int 0)]

theorem bad_clash_02_verdict : verdict bad_clash_02 = .rejected [.indexRange, .rowsCommute] := by decide +kernel

def bad_clash_03 : Raw :=
  .obj [("kind", .text "clash"), ("X", .list [cells [1]]), ("Z", .list [cells [1]]), ("row", .int 0), ("other",
    .int 64)]

theorem bad_clash_03_verdict : verdict bad_clash_03 = .rejected [.indexRange, .rowsCommute] := by decide +kernel

def bad_product_01 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1], cells [1, 1]]), ("second", .list [cells [1, 1],
    cells [1, 1]]), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0], cells [1, 0, 1, 0,
    0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0], cells [1, 1, 0, 0, 0,
    1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension", .int 1)]

theorem bad_product_01_verdict : verdict bad_product_01 = .rejected [.homologyMismatch] := by decide +kernel

def bad_product_02 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1], cells [1, 1]]), ("second", .list [cells [1, 1],
    cells [1, 1]]), ("X", .list [cells [1, 1, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0], cells [1, 0, 1, 0,
    0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0], cells [1, 1, 0, 0, 0,
    1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension", .int 2)]

theorem bad_product_02_verdict : verdict bad_product_02 = .rejected [.productXMismatch] := by decide +kernel

def bad_product_03 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1], cells [1, 1]]), ("second", .list [cells [1, 1],
    cells [1, 1]]), ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0], cells [1, 0, 1, 0,
    0, 0, 1, 1], cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0], cells [1, 1, 0, 0, 0,
    1, 0, 1], cells [0, 0, 1, 1, 1, 0, 1, 0]]), ("dimension", .int 2)]

theorem bad_product_03_verdict : verdict bad_product_03 = .rejected [.productZMismatch] := by decide +kernel

def bad_product_04 : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("second", .list [cells [1, 1, 0], cells [0, 1, 1]]), ("X", .list [cells [1, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1,
    0, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]]), ("Z",
    .list [cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
    cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 0, 0, 1]]), ("dimension", .int 4)]

theorem bad_product_04_verdict : verdict bad_product_04 = .rejected [.productXMismatch, .productZMismatch] := by decide +kernel

end CodingHomology.Suite
