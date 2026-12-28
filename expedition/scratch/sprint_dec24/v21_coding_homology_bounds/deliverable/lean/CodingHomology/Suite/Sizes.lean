import CodingHomology.Reader
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

def good_optimal_simplex : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "plotkin")]

theorem good_optimal_simplex_verdict : verdict good_optimal_simplex = .accepted := by decide +kernel

def good_optimal_hadamard_12 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 11), ("distance", .int 6), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], cells [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0], cells [0, 1,
    1, 0, 1, 0, 0, 0, 1, 1, 1], cells [1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1], cells [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1],
    cells [1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0], cells [0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0], cells [0, 0, 1, 1, 1, 0, 1, 1,
    0, 1, 0], cells [0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1]]), ("bound", .text "plotkin")]

theorem good_optimal_hadamard_12_verdict : verdict good_optimal_hadamard_12 = .accepted := by decide +kernel

def good_optimal_hamming : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 1, 1, 0, 0, 0, 0], cells [1, 0, 0, 1, 1, 0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [0, 1, 0, 1,
    0, 1, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 1, 1, 0], cells [1, 1, 0,
    1, 0, 0, 1], cells [0, 0, 1, 1, 0, 0, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    0, 0, 0, 1, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1], cells [1, 1, 1, 1, 1, 1, 1]]),
    ("bound", .text "hamming")]

theorem good_optimal_hamming_verdict : verdict good_optimal_hamming = .accepted := by decide +kernel

def good_optimal_parity_4 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 4), ("distance", .int 2), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 0, 0], cells [1, 0, 1, 0], cells [0, 1, 1, 0], cells [1, 0, 0, 1], cells [0, 1, 0, 1], cells [0, 0,
    1, 1], cells [1, 1, 1, 1]]), ("bound", .text "singleton")]

theorem good_optimal_parity_4_verdict : verdict good_optimal_parity_4 = .accepted := by decide +kernel

def good_optimal_repetition_6 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 6), ("distance", .int 6), ("words", .list [cells [0, 0, 0, 0, 0,
    0], cells [1, 1, 1, 1, 1, 1]]), ("bound", .text "singleton")]

theorem good_optimal_repetition_6_verdict : verdict good_optimal_repetition_6 = .accepted := by decide +kernel

def good_optimal_four_three : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 4), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 1, 0]]), ("bound", .text "plotkin")]

theorem good_optimal_four_three_verdict : verdict good_optimal_four_three = .accepted := by decide +kernel

def good_optimal_empty_words : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 0), ("distance", .int 1), ("words", .list [.list []]), ("bound",
    .text "singleton")]

theorem good_optimal_empty_words_verdict : verdict good_optimal_empty_words = .accepted := by decide +kernel

def good_excluded_four_two_three : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem good_excluded_four_two_three_verdict : verdict good_excluded_four_two_three = .accepted := by decide +kernel

def good_excluded_six_three_four : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 6), ("dimension", .int 3), ("distance", .int 4), ("bound",
    .text "plotkin")]

theorem good_excluded_six_three_four_verdict : verdict good_excluded_six_three_four = .accepted := by decide +kernel

def good_excluded_seven_five_three : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 7), ("dimension", .int 5), ("distance", .int 3), ("bound",
    .text "hamming")]

theorem good_excluded_seven_five_three_verdict : verdict good_excluded_seven_five_three = .accepted := by decide +kernel

def good_excluded_five_three_four : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 5), ("dimension", .int 3), ("distance", .int 4), ("bound",
    .text "singleton")]

theorem good_excluded_five_three_four_verdict : verdict good_excluded_five_three_four = .accepted := by decide +kernel

def good_excluded_sixty_four : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 64), ("dimension", .int 58), ("distance", .int 3), ("bound",
    .text "hamming")]

theorem good_excluded_sixty_four_verdict : verdict good_excluded_sixty_four = .accepted := by decide +kernel

def good_excluded_quarter_rate : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 40), ("dimension", .int 10), ("distance", .int 21), ("bound",
    .text "plotkin")]

theorem good_excluded_quarter_rate_verdict : verdict good_excluded_quarter_rate = .accepted := by decide +kernel

def good_maximal_greedy_7_3 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 7), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 1, 1, 0, 0, 0, 0], cells [1, 0, 0, 1, 1, 0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [0, 1, 0, 1,
    0, 1, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 1, 1, 0], cells [1, 1, 0,
    1, 0, 0, 1], cells [0, 0, 1, 1, 0, 0, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    0, 0, 0, 1, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1], cells [1, 1, 1, 1, 1, 1, 1]])]

theorem good_maximal_greedy_7_3_verdict : verdict good_maximal_greedy_7_3 = .accepted := by decide +kernel

def good_maximal_greedy_6_4 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 6), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0], cells [1, 1, 1, 1, 0, 0], cells [1, 1, 0, 0, 1, 1], cells [0, 0, 1, 1, 1, 1]])]

theorem good_maximal_greedy_6_4_verdict : verdict good_maximal_greedy_6_4 = .accepted := by decide +kernel

def good_maximal_greedy_8_5 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 8), ("distance", .int 5), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0, 0], cells [1, 1, 1, 1, 1, 0, 0, 0], cells [1, 1, 0, 0, 0, 1, 1, 1], cells [0, 0, 1, 1, 1, 1, 1, 1]])]

theorem good_maximal_greedy_8_5_verdict : verdict good_maximal_greedy_8_5 = .accepted := by decide +kernel

def good_maximal_two_words : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 4), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 1, 1]])]

theorem good_maximal_two_words_verdict : verdict good_maximal_two_words = .accepted := by decide +kernel

def good_maximal_small_but_stuck : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 5), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0, 0],
    cells [1, 1, 1, 0, 0], cells [1, 0, 0, 1, 1], cells [0, 1, 1, 1, 1]])]

theorem good_maximal_small_but_stuck_verdict : verdict good_maximal_small_but_stuck = .accepted := by decide +kernel

def good_maximal_single : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 3), ("distance", .int 4), ("words", .list [cells [1, 0, 1]])]

theorem good_maximal_single_verdict : verdict good_maximal_single = .accepted := by decide +kernel

def bad_optimal_01 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 0, 0, 0, 0, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "plotkin")]

theorem bad_optimal_01_verdict : verdict bad_optimal_01 = .rejected [.tooClose] := by decide +kernel

def bad_optimal_02 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "plotkin")]

theorem bad_optimal_02_verdict : verdict bad_optimal_02 = .rejected [.boundNotApplicable] := by decide +kernel

def bad_optimal_03 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "hamming")]

theorem bad_optimal_03_verdict : verdict bad_optimal_03 = .rejected [.notTight] := by decide +kernel

def bad_optimal_04 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 7), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "singleton")]

theorem bad_optimal_04_verdict : verdict bad_optimal_04 = .rejected [.notTight] := by decide +kernel

def bad_optimal_05 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 11), ("distance", .int 6), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1], cells [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0], cells [0, 1,
    1, 0, 1, 0, 0, 0, 1, 1, 1], cells [1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1], cells [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1],
    cells [1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0], cells [0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0], cells [0, 0, 1, 1, 1, 0, 1, 1,
    0, 1, 0], cells [0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1], cells [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0]]), ("bound",
    .text "plotkin")]

theorem bad_optimal_05_verdict : verdict bad_optimal_05 = .rejected [.notTight] := by decide +kernel

def bad_optimal_06 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 4), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 1, 0], cells [1, 1, 0, 0]]), ("bound", .text "singleton")]

theorem bad_optimal_06_verdict : verdict bad_optimal_06 = .rejected [.tooClose, .notTight] := by decide +kernel

def bad_optimal_07 : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 4), ("distance", .int 0), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 0, 0]]), ("bound", .text "hamming")]

theorem bad_optimal_07_verdict : verdict bad_optimal_07 = .rejected [.boundNotApplicable, .notTight] := by decide +kernel

def bad_excluded_01 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "singleton")]

theorem bad_excluded_01_verdict : verdict bad_excluded_01 = .rejected [.boundAllows] := by decide +kernel

def bad_excluded_02 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 1), ("distance", .int 3), ("bound",
    .text "hamming")]

theorem bad_excluded_02_verdict : verdict bad_excluded_02 = .rejected [.boundAllows] := by decide +kernel

def bad_excluded_03 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 2), ("bound",
    .text "plotkin")]

theorem bad_excluded_03_verdict : verdict bad_excluded_03 = .rejected [.boundNotApplicable] := by decide +kernel

def bad_excluded_04 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 0), ("bound",
    .text "singleton")]

theorem bad_excluded_04_verdict : verdict bad_excluded_04 = .rejected [.boundNotApplicable, .boundAllows] := by decide +kernel

def bad_excluded_05 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 64), ("dimension", .int 57), ("distance", .int 3), ("bound",
    .text "hamming")]

theorem bad_excluded_05_verdict : verdict bad_excluded_05 = .rejected [.boundAllows] := by decide +kernel

def bad_maximal_01 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 7), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 1, 1, 0, 0, 0, 0], cells [1, 0, 0, 1, 1, 0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [0, 1, 0, 1,
    0, 1, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 1, 1, 0], cells [1, 1, 0,
    1, 0, 0, 1], cells [0, 0, 1, 1, 0, 0, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    0, 0, 0, 1, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1], cells [1, 1, 1, 1, 1, 1, 1]])]

theorem bad_maximal_01_verdict : verdict bad_maximal_01 = .rejected [.tooClose] := by decide +kernel

def bad_maximal_02 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 7), ("distance", .int 1), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 1, 1, 0, 0, 0, 0], cells [1, 0, 0, 1, 1, 0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [0, 1, 0, 1,
    0, 1, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 1, 1, 0], cells [1, 1, 0,
    1, 0, 0, 1], cells [0, 0, 1, 1, 0, 0, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    0, 0, 0, 1, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1], cells [1, 1, 1, 1, 1, 1, 1]])]

theorem bad_maximal_02_verdict : verdict bad_maximal_02 = .rejected [.uncovered] := by decide +kernel

def bad_maximal_03 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 7), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [1, 1, 1, 0, 0, 0, 0], cells [1, 0, 0, 1, 1, 0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [0, 1, 0, 1,
    0, 1, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [0, 0, 1, 0, 1, 1, 0], cells [1, 1, 0,
    1, 0, 0, 1], cells [0, 0, 1, 1, 0, 0, 1], cells [0, 1, 0, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    0, 0, 0, 1, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]])]

theorem bad_maximal_03_verdict : verdict bad_maximal_03 = .rejected [.uncovered] := by decide +kernel

def bad_maximal_04 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 4), ("distance", .int 0), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 1, 1]])]

theorem bad_maximal_04_verdict : verdict bad_maximal_04 = .rejected [.distanceZero, .uncovered] := by decide +kernel

def bad_maximal_05 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 4), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 0, 0, 0]])]

theorem bad_maximal_05_verdict : verdict bad_maximal_05 = .rejected [.tooClose, .uncovered] := by decide +kernel

def bad_maximal_06 : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 0), ("distance", .int 0), ("words", .list [.list []])]

theorem bad_maximal_06_verdict : verdict bad_maximal_06 = .rejected [.distanceZero] := by decide +kernel

end CodingHomology.Suite
