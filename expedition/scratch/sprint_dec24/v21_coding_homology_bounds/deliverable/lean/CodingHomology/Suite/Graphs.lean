import CodingHomology.Reader
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

def good_four_cycle_stall : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("row", .int 0), ("other", .int 1), ("place", .int 0), ("otherPlace", .int 1)]

theorem good_four_cycle_stall_verdict : verdict good_four_cycle_stall = .accepted := by decide +kernel

def good_four_cycle_hamming : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("row", .int 0), ("other", .int 1), ("place", .int 2), ("otherPlace", .int 6)]

theorem good_four_cycle_hamming_verdict : verdict good_four_cycle_hamming = .accepted := by decide +kernel

def good_four_cycle_smallest : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1], cells [1, 1]]), ("row", .int 1), ("other",
    .int 0), ("place", .int 1), ("otherPlace", .int 0)]

theorem good_four_cycle_smallest_verdict : verdict good_four_cycle_smallest = .accepted := by decide +kernel

def good_one_round_plane_2 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0], cells [0, 1, 1, 0, 1, 0, 0],
    cells [0, 0, 1, 1, 0, 1, 0], cells [0, 0, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 1, 1, 0], cells [0, 1, 0, 0, 0, 1,
    1], cells [1, 0, 1, 0, 0, 0, 1]]), ("errors", .int 1)]

theorem good_one_round_plane_2_verdict : verdict good_one_round_plane_2 = .accepted := by decide +kernel

def good_one_round_plane_3 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], cells [0, 1, 1,
    0, 1, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0, 1, 0, 0,
    0, 0, 0, 1], cells [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0], cells [0, 0, 0, 0,
    1, 0, 0, 0, 1, 1, 0, 1, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    1, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]]),
    ("errors", .int 2)]

theorem good_one_round_plane_3_verdict : verdict good_one_round_plane_3 = .accepted := by decide +kernel

def good_one_round_plane_4 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0,
    0, 0], cells [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 1, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    cells [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [1, 0,
    1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0,
    0], cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 1], cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], cells [0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 1, 1], cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1]]), ("errors", .int 2)]

theorem good_one_round_plane_4_verdict : verdict good_one_round_plane_4 = .accepted := by decide +kernel

def good_one_round_ring_5 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1,
    1, 0], cells [0, 0, 0, 1, 1], cells [1, 0, 0, 0, 1]]), ("errors", .int 1)]

theorem good_one_round_ring_5_verdict : verdict good_one_round_ring_5 = .accepted := by decide +kernel

def good_one_round_tetrahedron : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 1, 0, 0, 0], cells [1, 0, 0, 1, 1, 0], cells [0,
    1, 0, 1, 0, 1], cells [0, 0, 1, 0, 1, 1]]), ("errors", .int 1)]

theorem good_one_round_tetrahedron_verdict : verdict good_one_round_tetrahedron = .accepted := by decide +kernel

def good_stall_twelve_places : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("distance", .int 5), ("error", cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_stall_twelve_places_verdict : verdict good_stall_twelve_places = .accepted := by decide +kernel

def good_stall_ring_5 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1], cells [1, 0, 0, 0, 1]]), ("distance", .int 5), ("error", cells [0, 1, 1, 0, 0])]

theorem good_stall_ring_5_verdict : verdict good_stall_ring_5 = .accepted := by decide +kernel

def good_stall_ring_7 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 1,
    1], cells [1, 0, 0, 0, 0, 0, 1]]), ("distance", .int 7), ("error", cells [0, 1, 1, 1, 0, 0, 0])]

theorem good_stall_ring_7_verdict : verdict good_stall_ring_7 = .accepted := by decide +kernel

def good_stall_path_5 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1]]), ("distance", .int 5), ("error", cells [1, 1, 0, 0, 0])]

theorem good_stall_path_5_verdict : verdict good_stall_path_5 = .accepted := by decide +kernel

def good_uniform_two_four : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 1], .list [.int 0, .int 1,
    .int 1, .int 2]]), ("rank", .int 2)]

theorem good_uniform_two_four_verdict : verdict good_uniform_two_four = .accepted := by decide +kernel

def good_uniform_triangle : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1], cells [0, 1, 1]]), ("rank",
    .int 2)]

theorem good_uniform_triangle_verdict : verdict good_uniform_triangle = .accepted := by decide +kernel

def good_uniform_one_five : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 1, 1, 1, 1]]), ("rank", .int 1)]

theorem good_uniform_one_five_verdict : verdict good_uniform_one_five = .accepted := by decide +kernel

def good_uniform_three_four : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 0, 0, 1], cells [0, 1, 0, 1],
    cells [0, 0, 1, 1]]), ("rank", .int 3)]

theorem good_uniform_three_four_verdict : verdict good_uniform_three_four = .accepted := by decide +kernel

def good_uniform_three_four_ternary : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 3), ("matrix", .list [cells [1, 0, 0, 1], cells [0, 1, 0, 1],
    cells [0, 0, 1, 1]]), ("rank", .int 3)]

theorem good_uniform_three_four_ternary_verdict : verdict good_uniform_three_four_ternary = .accepted := by decide +kernel

def good_uniform_free : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 3), ("matrix", .list [cells [1, 0], .list [.int 2, .int 1]]),
    ("rank", .int 2)]

theorem good_uniform_free_verdict : verdict good_uniform_free = .accepted := by decide +kernel

def good_uniform_none : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [0, 0, 0]]), ("rank", .int 0)]

theorem good_uniform_none_verdict : verdict good_uniform_none = .accepted := by decide +kernel

def good_plane_fano : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool true)]

theorem good_plane_fano_verdict : verdict good_plane_fano = .accepted := by decide +kernel

def good_plane_fano_other_basis : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [1, 1, 0, 0,
    1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool true)]

theorem good_plane_fano_other_basis_verdict : verdict good_plane_fano_other_basis = .accepted := by decide +kernel

def good_plane_fano_four_rows : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool true)]

theorem good_plane_fano_four_rows_verdict : verdict good_plane_fano_four_rows = .accepted := by decide +kernel

def good_plane_non_fano : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool false)]

theorem good_plane_non_fano_verdict : verdict good_plane_non_fano = .accepted := by decide +kernel

def good_plane_non_fano_scaled : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], .list [.int 0, .int 0, .int 0, .int 2, .int 2, .int 2, .int 2]]), ("allLines", .bool false)]

theorem good_plane_non_fano_scaled_verdict : verdict good_plane_non_fano_scaled = .accepted := by decide +kernel

def good_regular_four_vertices : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 0, 0, 1, 1, 0], cells [0, 1, 0, 1, 0, 1], cells [0, 0,
    1, 0, 1, 1]]), ("ternary", .list [cells [1, 0, 0, 1, 1, 0], .list [.int 0, .int 1, .int 0, .int 2, .int 0,
    .int 1], .list [.int 0, .int 0, .int 1, .int 0, .int 2, .int 2]])]

theorem good_regular_four_vertices_verdict : verdict good_regular_four_vertices = .accepted := by decide +kernel

def good_regular_triangle : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 1, 0], cells [0, 1, 1], cells [1, 0, 1]]), ("ternary",
    .list [.list [.int 1, .int 2, .int 0], .list [.int 0, .int 1, .int 2], .list [.int 2, .int 0, .int 1]])]

theorem good_regular_triangle_verdict : verdict good_regular_triangle = .accepted := by decide +kernel

def good_regular_parallel : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 1]]), ("ternary", .list [.list [.int 1, .int 2]])]

theorem good_regular_parallel_verdict : verdict good_regular_parallel = .accepted := by decide +kernel

def good_regular_three_four : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 0, 0, 1], cells [0, 1, 0, 1], cells [0, 0, 1, 1]]),
    ("ternary", .list [.list [.int 1, .int 0, .int 0, .int 2], cells [0, 1, 0, 1], cells [0, 0, 1, 1]])]

theorem good_regular_three_four_verdict : verdict good_regular_three_four = .accepted := by decide +kernel

def good_minor_fano_line : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("rows", .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 2, .int 4,
    .int 5]), ("determinant", .int (-2))]

theorem good_minor_fano_line_verdict : verdict good_minor_fano_line = .accepted := by decide +kernel

def good_minor_signs : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", cells [0, 1]),
    ("columns", cells [0, 1]), ("determinant", .int (-2))]

theorem good_minor_signs_verdict : verdict good_minor_signs = .accepted := by decide +kernel

def good_minor_triangle : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1, 0], cells [0, 1, 1], cells [1, 0, 1]]), ("rows",
    .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 0, .int 1, .int 2]), ("determinant", .int 2)]

theorem good_minor_triangle_verdict : verdict good_minor_triangle = .accepted := by decide +kernel

def good_minor_five_ring : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1], cells [1, 0, 0, 0, 1]]), ("rows", .list [.int 0, .int 1, .int 2, .int 3, .int 4]),
    ("columns", .list [.int 0, .int 1, .int 2, .int 3, .int 4]), ("determinant", .int 2)]

theorem good_minor_five_ring_verdict : verdict good_minor_five_ring = .accepted := by decide +kernel

def good_minor_single_entry : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0], .list [.int 0, .int 3]]), ("rows", cells [1]),
    ("columns", cells [1]), ("determinant", .int 3)]

theorem good_minor_single_entry_verdict : verdict good_minor_single_entry = .accepted := by decide +kernel

def good_minor_inside : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [0, 1, 0, 1], cells [1, 0, 0, 1], .list [.int 0, .int 1,
    .int 0, .int (-1)]]), ("rows", .list [.int 0, .int 2]), ("columns", .list [.int 1, .int 3]), ("determinant",
    .int (-2))]

theorem good_minor_inside_verdict : verdict good_minor_inside = .accepted := by decide +kernel

def bad_fourCycle_01 : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("row", .int 0), ("other", .int 1), ("place", .int 0), ("otherPlace", .int 2)]

theorem bad_fourCycle_01_verdict : verdict bad_fourCycle_01 = .rejected [.notFourCycle] := by decide +kernel

def bad_fourCycle_02 : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("row", .int 0), ("other", .int 0), ("place", .int 0), ("otherPlace", .int 1)]

theorem bad_fourCycle_02_verdict : verdict bad_fourCycle_02 = .rejected [.notFourCycle] := by decide +kernel

def bad_fourCycle_03 : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("row", .int 0), ("other", .int 1), ("place", .int 0), ("otherPlace", .int 0)]

theorem bad_fourCycle_03_verdict : verdict bad_fourCycle_03 = .rejected [.notFourCycle] := by decide +kernel

def bad_fourCycle_04 : Raw :=
  .obj [("kind", .text "fourCycle"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("row", .int 9), ("other", .int 1), ("place", .int 0), ("otherPlace", .int 1)]

theorem bad_fourCycle_04_verdict : verdict bad_fourCycle_04 = .rejected [.indexRange, .notFourCycle] := by decide +kernel

def bad_oneRound_01 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0], cells [0, 1, 1, 0, 1, 0, 0],
    cells [0, 0, 1, 1, 0, 1, 0], cells [0, 0, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 1, 1, 0], cells [0, 1, 0, 0, 0, 1,
    1], cells [1, 0, 1, 0, 0, 0, 1]]), ("errors", .int 2)]

theorem bad_oneRound_01_verdict : verdict bad_oneRound_01 = .rejected [.degreeTooSmall] := by decide +kernel

def bad_oneRound_02 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 1, 1, 0, 0, 0], cells [0, 1, 1, 0, 1, 0, 0],
    cells [0, 0, 1, 1, 0, 1, 0], cells [0, 0, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 1, 1, 0], cells [0, 1, 0, 0, 0, 1,
    1], cells [1, 0, 1, 0, 0, 0, 1]]), ("errors", .int 1)]

theorem bad_oneRound_02_verdict : verdict bad_oneRound_02 = .rejected [.sharedPlaces] := by decide +kernel

def bad_oneRound_03 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0,
    0, 0], cells [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 1, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    cells [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [1, 0,
    1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0,
    0], cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 1], cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], cells [0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 1, 1], cells [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1]]), ("errors", .int 3)]

theorem bad_oneRound_03_verdict : verdict bad_oneRound_03 = .rejected [.degreeTooSmall] := by decide +kernel

def bad_oneRound_04 : Raw :=
  .obj [("kind", .text "oneRound"), ("checks", .list [cells [1, 1, 0], cells [1, 1, 1]]), ("errors", .int 1)]

theorem bad_oneRound_04_verdict : verdict bad_oneRound_04 = .rejected [.sharedPlaces, .degreeTooSmall] := by decide +kernel

def bad_stall_01 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("distance", .int 5), ("error", cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_stall_01_verdict : verdict bad_stall_01 = .rejected [.notStalled] := by decide +kernel

def bad_stall_02 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("distance", .int 5), ("error", cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_stall_02_verdict : verdict bad_stall_02 = .rejected [.notStalled] := by decide +kernel

def bad_stall_03 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("distance", .int 6), ("error", cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_stall_03_verdict : verdict bad_stall_03 = .rejected [.lighterWord] := by decide +kernel

def bad_stall_04 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("distance", .int 4), ("error", cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_stall_04_verdict : verdict bad_stall_04 = .rejected [.tooManyErrors] := by decide +kernel

def bad_stall_05 : Raw :=
  .obj [("kind", .text "stall"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1], cells [1, 0, 0, 0, 1]]), ("distance", .int 5), ("error", cells [1, 1, 1, 1, 1])]

theorem bad_stall_05_verdict : verdict bad_stall_05 = .rejected [.tooManyErrors, .notStalled] := by decide +kernel

def bad_uniform_01 : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 1], .list [.int 0, .int 1,
    .int 1, .int 2]]), ("rank", .int 1)]

theorem bad_uniform_01_verdict : verdict bad_uniform_01 = .rejected [.notUniform] := by decide +kernel

def bad_uniform_02 : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 1], cells [0, 1, 1, 0]]),
    ("rank", .int 2)]

theorem bad_uniform_02_verdict : verdict bad_uniform_02 = .rejected [.notUniform] := by decide +kernel

def bad_uniform_03 : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 1], cells [0, 1, 1, 1]]),
    ("rank", .int 2)]

theorem bad_uniform_03_verdict : verdict bad_uniform_03 = .rejected [.notUniform] := by decide +kernel

def bad_plane_01 : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool true)]

theorem bad_plane_01_verdict : verdict bad_plane_01 = .rejected [.notPlane] := by decide +kernel

def bad_plane_02 : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool false)]

theorem bad_plane_02_verdict : verdict bad_plane_02 = .rejected [.notPlane] := by decide +kernel

def bad_plane_03 : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 3), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool true)]

theorem bad_plane_03_verdict : verdict bad_plane_03 = .rejected [.notPlane] := by decide +kernel

def bad_plane_04 : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .bool false)]

theorem bad_plane_04_verdict : verdict bad_plane_04 = .rejected [.notPlane] := by decide +kernel

def bad_regular_01 : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 0, 0, 1, 1, 0], cells [0, 1, 0, 1, 0, 1], cells [0, 0,
    1, 0, 1, 1]]), ("ternary", .list [cells [1, 0, 0, 1, 1, 0], cells [0, 1, 0, 1, 0, 1], cells [0, 0, 1, 0, 1, 1]])]

theorem bad_regular_01_verdict : verdict bad_regular_01 = .rejected [.matroidsDiffer] := by decide +kernel

def bad_regular_02 : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 0, 0, 1], cells [0, 1, 0, 1], cells [0, 0, 1, 1]]),
    ("ternary", .list [.list [.int 1, .int 0, .int 0, .int 2], cells [0, 1, 0, 0], cells [0, 0, 1, 1]])]

theorem bad_regular_02_verdict : verdict bad_regular_02 = .rejected [.matroidsDiffer] := by decide +kernel

def bad_minor_01 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("rows", .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 2, .int 4,
    .int 5]), ("determinant", .int 2)]

theorem bad_minor_01_verdict : verdict bad_minor_01 = .rejected [.determinantMismatch] := by decide +kernel

def bad_minor_02 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("rows", .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 0, .int 1,
    .int 3]), ("determinant", .int 1)]

theorem bad_minor_02_verdict : verdict bad_minor_02 = .rejected [.smallDeterminant] := by decide +kernel

def bad_minor_03 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("rows", .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 0, .int 1,
    .int 3]), ("determinant", .int (-2))]

theorem bad_minor_03_verdict : verdict bad_minor_03 = .rejected [.determinantMismatch] := by decide +kernel

def bad_minor_04 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("rows", .list [.int 0, .int 1, .int 2]), ("columns", .list [.int 4, .int 2,
    .int 5]), ("determinant", .int 2)]

theorem bad_minor_04_verdict : verdict bad_minor_04 = .rejected [.notIncreasing] := by decide +kernel

def bad_minor_05 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", .list [.int 0,
    .int 2]), ("columns", cells [0, 1]), ("determinant", .int (-2))]

theorem bad_minor_05_verdict : verdict bad_minor_05 = .rejected [.notIncreasing, .determinantMismatch] := by decide +kernel

def bad_minor_06 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", cells [1, 1]),
    ("columns", cells [0, 1]), ("determinant", .int 1)]

theorem bad_minor_06_verdict : verdict bad_minor_06 = .rejected [.notIncreasing, .determinantMismatch, .smallDeterminant] := by decide +kernel

def bad_minor_07 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", cells [0, 1]),
    ("columns", cells [0]), ("determinant", .int (-2))]

theorem bad_minor_07_verdict : verdict bad_minor_07 = .rejected [.notIncreasing, .determinantMismatch] := by decide +kernel

end CodingHomology.Suite
