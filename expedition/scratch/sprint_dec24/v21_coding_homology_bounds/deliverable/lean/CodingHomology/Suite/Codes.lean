import CodingHomology.Reader
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

def good_code_hamming : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem good_code_hamming_verdict : verdict good_code_hamming = .accepted := by decide +kernel

def good_code_simplex : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [0,
    0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 3), ("distance", .int 4), ("word", cells [1,
    0, 1, 0, 1, 0, 1])]

theorem good_code_simplex_verdict : verdict good_code_simplex = .accepted := by decide +kernel

def good_code_extended_hamming : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 1, 1, 1, 1, 1, 1], cells [0, 1, 0, 1, 0, 1, 0, 1],
    cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 4),
    ("word", cells [1, 1, 1, 1, 0, 0, 0, 0])]

theorem good_code_extended_hamming_verdict : verdict good_code_extended_hamming = .accepted := by decide +kernel

def good_code_hamming_15 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], cells [0, 1,
    1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0, 0,
    0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]), ("dimension", .int 11), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_code_hamming_15_verdict : verdict good_code_hamming_15 = .accepted := by decide +kernel

def good_code_repetition_5 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1]]), ("dimension", .int 1), ("distance", .int 5), ("word", cells [1, 1, 1, 1, 1])]

theorem good_code_repetition_5_verdict : verdict good_code_repetition_5 = .accepted := by decide +kernel

def good_code_repetition_ring : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1], cells [1, 0, 0, 0, 1]]), ("dimension", .int 1), ("distance", .int 5), ("word",
    cells [1, 1, 1, 1, 1])]

theorem good_code_repetition_ring_verdict : verdict good_code_repetition_ring = .accepted := by decide +kernel

def good_code_parity_6 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 1, 1, 1, 1]]), ("dimension", .int 5), ("distance",
    .int 2), ("word", cells [1, 1, 0, 0, 0, 0])]

theorem good_code_parity_6_verdict : verdict good_code_parity_6 = .accepted := by decide +kernel

def good_code_six_three_three : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 0, 1, 0, 0], cells [1, 0, 1, 0, 1, 0], cells [0, 1, 1,
    0, 0, 1]]), ("dimension", .int 3), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0])]

theorem good_code_six_three_three_verdict : verdict good_code_six_three_three = .accepted := by decide +kernel

def good_code_twelve_four_five : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("dimension", .int 4), ("distance", .int 5), ("word", cells [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0])]

theorem good_code_twelve_four_five_verdict : verdict good_code_twelve_four_five = .accepted := by decide +kernel

def good_code_whole_space : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [0, 0, 0]]), ("dimension", .int 3), ("distance", .int 1),
    ("word", cells [1, 0, 0])]

theorem good_code_whole_space_verdict : verdict good_code_whole_space = .accepted := by decide +kernel

def good_dual_hamming_simplex : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1],
    cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]])]

theorem good_dual_hamming_simplex_verdict : verdict good_dual_hamming_simplex = .accepted := by decide +kernel

def good_dual_simplex_hamming : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("checks", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]])]

theorem good_dual_simplex_hamming_verdict : verdict good_dual_simplex_hamming = .accepted := by decide +kernel

def good_dual_repetition_parity : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 1, 1, 1, 1, 1]]), ("checks", .list [cells [1, 1, 0,
    0, 0, 0], cells [0, 1, 1, 0, 0, 0], cells [0, 0, 1, 1, 0, 0], cells [0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 1,
    1]])]

theorem good_dual_repetition_parity_verdict : verdict good_dual_repetition_parity = .accepted := by decide +kernel

def good_dual_golay_24 : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1], cells [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 1,
    0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 1,
    0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1], cells [0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
    1, 1, 0, 0, 0, 1, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1]]),
    ("checks", .list [cells [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 1, 0,
    1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 1, 0, 1, 0,
    1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], cells [0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1,
    1, 0, 0, 0, 1, 1, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1]])]

theorem good_dual_golay_24_verdict : verdict good_dual_golay_24 = .accepted := by decide +kernel

def good_dual_reed_muller_16 : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    cells [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]),
    ("checks", .list [cells [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], cells [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
    1, 0, 1, 0, 1], cells [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0,
    0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], cells [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    1, 0, 0, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]])]

theorem good_dual_reed_muller_16_verdict : verdict good_dual_reed_muller_16 = .accepted := by decide +kernel

def good_self_dual_two : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 1]])]

theorem good_self_dual_two_verdict : verdict good_self_dual_two = .accepted := by decide +kernel

def good_self_dual_pairs : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 1, 0, 0, 0, 0], cells [0, 0, 1, 1, 0, 0],
    cells [0, 0, 0, 0, 1, 1]])]

theorem good_self_dual_pairs_verdict : verdict good_self_dual_pairs = .accepted := by decide +kernel

def good_self_dual_extended_hamming : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 1, 1, 1, 1, 1, 1, 1], cells [0, 1, 0, 1, 0, 1, 0,
    1], cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 1, 1]])]

theorem good_self_dual_extended_hamming_verdict : verdict good_self_dual_extended_hamming = .accepted := by decide +kernel

def good_self_dual_golay_24 : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1], cells [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0,
    0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0,
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    1], cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 1,
    0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1], cells [0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
    0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1,
    1]])]

theorem good_self_dual_golay_24_verdict : verdict good_self_dual_golay_24 = .accepted := by decide +kernel

def good_weights_hamming : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 7,
    .int 7, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0,
    .int 0])]

theorem good_weights_hamming_verdict : verdict good_weights_hamming = .accepted := by decide +kernel

def good_weights_simplex : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0,
    .int 0]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 7, .int 7, .int 0, .int 0, .int 1])]

theorem good_weights_simplex_verdict : verdict good_weights_simplex = .accepted := by decide +kernel

def good_weights_extended_hamming : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1, 1, 1, 1], cells [0, 1, 0, 1, 0, 1, 0,
    1], cells [0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0,
    .int 0, .int 14, .int 0, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0,
    .int 14, .int 0, .int 0, .int 0, .int 1])]

theorem good_weights_extended_hamming_verdict : verdict good_weights_extended_hamming = .accepted := by decide +kernel

def good_weights_repetition_5 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1]]), ("weights", cells [1, 0, 0, 0, 0,
    1]), ("dualWeights", .list [.int 1, .int 0, .int 10, .int 0, .int 5, .int 0])]

theorem good_weights_repetition_5_verdict : verdict good_weights_repetition_5 = .accepted := by decide +kernel

def good_weights_reed_muller_16 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    cells [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]),
    ("weights", .list [.int 1, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 30, .int 0, .int 0,
    .int 0, .int 0, .int 0, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0,
    .int 140, .int 0, .int 448, .int 0, .int 870, .int 0, .int 448, .int 0, .int 140, .int 0, .int 0, .int 0,
    .int 1])]

theorem good_weights_reed_muller_16_verdict : verdict good_weights_reed_muller_16 = .accepted := by decide +kernel

def good_decode_hamming_one : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("received", cells [1, 1, 1, 0, 1, 0, 0]), ("error", cells [0, 0, 0, 0, 1, 0, 0])]

theorem good_decode_hamming_one_verdict : verdict good_decode_hamming_one = .accepted := by decide +kernel

def good_decode_repetition_two : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 1, 0, 0, 0], cells [0, 1, 1, 0, 0], cells [0, 0, 1, 1,
    0], cells [0, 0, 0, 1, 1]]), ("received", cells [0, 1, 1, 0, 1]), ("error", cells [1, 0, 0, 1, 0])]

theorem good_decode_repetition_two_verdict : verdict good_decode_repetition_two = .accepted := by decide +kernel

def good_decode_golay_three : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("received", cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ("error", cells [0, 0,
    1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

theorem good_decode_golay_three_verdict : verdict good_decode_golay_three = .accepted := by decide +kernel

def good_decode_nothing : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("received", cells [1, 1, 1, 0, 0, 0, 0]), ("error", cells [0, 0, 0, 0, 0, 0, 0])]

theorem good_decode_nothing_verdict : verdict good_decode_nothing = .accepted := by decide +kernel

def good_decode_stalled_pattern : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], cells [1, 1, 0, 1, 0,
    1, 0, 1, 1, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    cells [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1], cells [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0], cells [0, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 0, 0], cells [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1], cells [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1]]),
    ("received", cells [1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0]), ("error", cells [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem good_decode_stalled_pattern_verdict : verdict good_decode_stalled_pattern = .accepted := by decide +kernel

def good_decode_tie : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 1, 1, 1]]), ("received", cells [1, 0, 0, 0]), ("error",
    cells [0, 0, 0, 1])]

theorem good_decode_tie_verdict : verdict good_decode_tie = .accepted := by decide +kernel

def good_perfect_hamming : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("radius", .int 1)]

theorem good_perfect_hamming_verdict : verdict good_perfect_hamming = .accepted := by decide +kernel

def good_perfect_hamming_15 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], cells [0,
    1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]), ("radius", .int 1)]

theorem good_perfect_hamming_15_verdict : verdict good_perfect_hamming_15 = .accepted := by decide +kernel

def good_perfect_golay : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("radius", .int 3)]

theorem good_perfect_golay_verdict : verdict good_perfect_golay = .accepted := by decide +kernel

def good_perfect_repetition_3 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 1, 0], cells [0, 1, 1]]), ("radius", .int 1)]

theorem good_perfect_repetition_3_verdict : verdict good_perfect_repetition_3 = .accepted := by decide +kernel

def good_perfect_repetition_7 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 1, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0],
    cells [0, 0, 1, 1, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0], cells [0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 1,
    1]]), ("radius", .int 3)]

theorem good_perfect_repetition_7_verdict : verdict good_perfect_repetition_7 = .accepted := by decide +kernel

def good_perfect_whole_space : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [0, 0, 0, 0]]), ("radius", .int 0)]

theorem good_perfect_whole_space_verdict : verdict good_perfect_whole_space = .accepted := by decide +kernel

def bad_code_01 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 3), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_code_01_verdict : verdict bad_code_01 = .rejected [.dimensionMismatch] := by decide +kernel

def bad_code_02 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 4), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_code_02_verdict : verdict bad_code_02 = .rejected [.lighterWord, .weightMismatch] := by decide +kernel

def bad_code_03 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 2), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_code_03_verdict : verdict bad_code_03 = .rejected [.weightMismatch] := by decide +kernel

def bad_code_04 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 0, 1, 0, 0, 0])]

theorem bad_code_04_verdict : verdict bad_code_04 = .rejected [.notAWord] := by decide +kernel

def bad_code_05 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [0, 0, 0, 0, 0, 0, 0])]

theorem bad_code_05_verdict : verdict bad_code_05 = .rejected [.zeroWord, .weightMismatch] := by decide +kernel

def bad_code_06 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [1,
    1, 1, 0, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem bad_code_06_verdict : verdict bad_code_06 = .rejected [.lighterWord, .notAWord] := by decide +kernel

def bad_code_07 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [0, 0, 0]]), ("dimension", .int 3), ("distance", .int 0),
    ("word", cells [0, 0, 0])]

theorem bad_code_07_verdict : verdict bad_code_07 = .rejected [.zeroWord] := by decide +kernel

def bad_code_08 : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [0, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 4), ("word", cells [1, 1, 1, 1, 0, 0,
    0, 0])]

theorem bad_code_08_verdict : verdict bad_code_08 = .rejected [.dimensionMismatch, .lighterWord] := by decide +kernel

def bad_dual_01 : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [0, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1],
    cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]])]

theorem bad_dual_01_verdict : verdict bad_dual_01 = .rejected [.notOrthogonal] := by decide +kernel

def bad_dual_02 : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [0, 1, 0, 0, 1, 0, 1], cells [0, 0, 1, 0, 1, 1, 0],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]])]

theorem bad_dual_02_verdict : verdict bad_dual_02 = .rejected [.rankMismatch] := by decide +kernel

def bad_dual_03 : Raw :=
  .obj [("kind", .text "dual"), ("generators", .list [cells [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1], cells [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 1,
    0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    cells [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 1,
    0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1], cells [0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
    1, 1, 0, 0, 0, 1, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1]]),
    ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]])]

theorem bad_dual_03_verdict : verdict bad_dual_03 = .rejected [.notOrthogonal, .rankMismatch] := by decide +kernel

def bad_selfDual_01 : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [0, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 1, 1, 0, 0, 1,
    1], cells [0, 0, 0, 0, 1, 1, 1, 1]])]

theorem bad_selfDual_01_verdict : verdict bad_selfDual_01 = .rejected [.rankMismatch] := by decide +kernel

def bad_selfDual_02 : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 1, 0, 0, 0, 0], cells [0, 0, 1, 1, 0, 0],
    cells [0, 0, 0, 0, 1, 0]])]

theorem bad_selfDual_02_verdict : verdict bad_selfDual_02 = .rejected [.notOrthogonal] := by decide +kernel

def bad_selfDual_03 : Raw :=
  .obj [("kind", .text "selfDual"), ("generators", .list [cells [1, 0], cells [0, 1]])]

theorem bad_selfDual_03_verdict : verdict bad_selfDual_03 = .rejected [.notOrthogonal, .rankMismatch] := by decide +kernel

def bad_weights_01 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 7,
    .int 7, .int 1, .int 0, .int 0]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0,
    .int 0])]

theorem bad_weights_01_verdict : verdict bad_weights_01 = .rejected [.weightsMismatch, .dualWeightsMismatch] := by decide +kernel

def bad_weights_02 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 7,
    .int 7, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 6, .int 1, .int 0,
    .int 0])]

theorem bad_weights_02_verdict : verdict bad_weights_02 = .rejected [.dualWeightsMismatch] := by decide +kernel

def bad_weights_03 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1], cells [1, 1, 1, 1, 1]]), ("weights",
    .list [.int 2, .int 0, .int 0, .int 0, .int 0, .int 2]), ("dualWeights", .list [.int 1, .int 0, .int 10, .int 0,
    .int 6, .int 0])]

theorem bad_weights_03_verdict : verdict bad_weights_03 = .rejected [.notIndependent, .dualWeightsMismatch] := by decide +kernel

def bad_weights_04 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1], cells [1, 1, 1, 1, 1]]), ("weights",
    .list [.int 2, .int 0, .int 0, .int 0, .int 0, .int 2]), ("dualWeights", .list [.int 1, .int 0, .int 10, .int 0,
    .int 5, .int 0])]

theorem bad_weights_04_verdict : verdict bad_weights_04 = .rejected [.notIndependent] := by decide +kernel

def bad_weights_05 : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1]]), ("weights", .list [.int 2, .int 0,
    .int 0, .int 0, .int 0, .int 0]), ("dualWeights", .list [.int 1, .int 5, .int 10, .int 10, .int 5, .int 1])]

theorem bad_weights_05_verdict : verdict bad_weights_05 = .rejected [.weightsMismatch] := by decide +kernel

def bad_decode_01 : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("received", cells [1, 1, 1, 0, 1, 0, 0]), ("error", cells [0, 0, 0, 0, 0, 1, 0])]

theorem bad_decode_01_verdict : verdict bad_decode_01 = .rejected [.syndromeMismatch] := by decide +kernel

def bad_decode_02 : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("received", cells [1, 1, 1, 0, 1, 0, 0]), ("error", cells [1, 1, 1, 0, 1, 0, 0])]

theorem bad_decode_02_verdict : verdict bad_decode_02 = .rejected [.lighterError] := by decide +kernel

def bad_decode_03 : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("received", cells [1, 1, 1, 0, 1, 0, 0]), ("error", cells [1, 1, 0, 0, 0, 0, 0])]

theorem bad_decode_03_verdict : verdict bad_decode_03 = .rejected [.syndromeMismatch, .lighterError] := by decide +kernel

def bad_decode_04 : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("received", cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ("error", cells [1, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem bad_decode_04_verdict : verdict bad_decode_04 = .rejected [.syndromeMismatch] := by decide +kernel

def bad_perfect_01 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("radius", .int 2)]

theorem bad_perfect_01_verdict : verdict bad_perfect_01 = .rejected [.syndromesCollide, .spaceLeft] := by decide +kernel

def bad_perfect_02 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("radius", .int 0)]

theorem bad_perfect_02_verdict : verdict bad_perfect_02 = .rejected [.spaceLeft] := by decide +kernel

def bad_perfect_03 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 0], cells [0, 1, 0]]), ("radius", .int 1)]

theorem bad_perfect_03_verdict : verdict bad_perfect_03 = .rejected [.syndromesCollide] := by decide +kernel

def bad_perfect_04 : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("radius", .int 2)]

theorem bad_perfect_04_verdict : verdict bad_perfect_04 = .rejected [.spaceLeft] := by decide +kernel

end CodingHomology.Suite
