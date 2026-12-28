import CodingHomology.Reader
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

def odd_a_list : Raw :=
  .list []

theorem odd_a_list_verdict : verdict odd_a_list = .refused .notObject := by decide +kernel

def odd_a_number : Raw :=
  .int 7

theorem odd_a_number_verdict : verdict odd_a_number = .refused .notObject := by decide +kernel

def odd_a_text : Raw :=
  .text "code"

theorem odd_a_text_verdict : verdict odd_a_text = .refused .notObject := by decide +kernel

def odd_null : Raw :=
  .null

theorem odd_null_verdict : verdict odd_null = .refused .notObject := by decide +kernel

def odd_no_kind : Raw :=
  .obj []

theorem odd_no_kind_verdict : verdict odd_no_kind = .refused .unknownKind := by decide +kernel

def odd_kind_unknown : Raw :=
  .obj [("kind", .text "forbidden"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_kind_unknown_verdict : verdict odd_kind_unknown = .refused .unknownKind := by decide +kernel

def odd_kind_capital : Raw :=
  .obj [("kind", .text "Excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_kind_capital_verdict : verdict odd_kind_capital = .refused .unknownKind := by decide +kernel

def odd_kind_as_list : Raw :=
  .obj [("kind", .list [.text "excluded"]), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3),
    ("bound", .text "plotkin")]

theorem odd_kind_as_list_verdict : verdict odd_kind_as_list = .refused .unknownKind := by decide +kernel

def odd_field_missing : Raw :=
  .obj [("kind", .text "excluded"), ("dimension", .int 2), ("distance", .int 3), ("bound", .text "plotkin")]

theorem odd_field_missing_verdict : verdict odd_field_missing = .refused .missingField := by decide +kernel

def odd_field_extra : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("size", .int 4), ("dimension", .int 2), ("distance",
    .int 3), ("bound", .text "plotkin")]

theorem odd_field_extra_verdict : verdict odd_field_extra = .refused .unknownField := by decide +kernel

def odd_field_renamed : Raw :=
  .obj [("kind", .text "excluded"), ("Length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_field_renamed_verdict : verdict odd_field_renamed = .refused .missingField := by decide +kernel

def odd_key_twice : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("length", .int 4), ("dimension", .int 2), ("distance",
    .int 3), ("bound", .text "plotkin")]

theorem odd_key_twice_verdict : verdict odd_key_twice = .refused .duplicateKey := by decide +kernel

def odd_kind_twice : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("kind", .text "code"), ("dimension", .int 2), ("distance",
    .int 3), ("bound", .text "plotkin")]

theorem odd_kind_twice_verdict : verdict odd_kind_twice = .refused .duplicateKey := by decide +kernel

def odd_key_twice_inside : Raw :=
  .obj [("kind", .text "excluded"), ("length", .obj [("a", .int 1), ("a", .int 1)]), ("dimension", .int 2),
    ("distance", .int 3), ("bound", .text "plotkin")]

theorem odd_key_twice_inside_verdict : verdict odd_key_twice_inside = .refused .duplicateKey := by decide +kernel

def odd_decimal : Raw :=
  .obj [("kind", .text "excluded"), ("length", .decimal), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_decimal_verdict : verdict odd_decimal = .refused .floatNumber := by decide +kernel

def odd_exponent : Raw :=
  .obj [("kind", .text "excluded"), ("length", .decimal), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_exponent_verdict : verdict odd_exponent = .refused .floatNumber := by decide +kernel

def odd_not_a_number : Raw :=
  .obj [("kind", .text "excluded"), ("length", .decimal), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_not_a_number_verdict : verdict odd_not_a_number = .refused .floatNumber := by decide +kernel

def odd_infinite : Raw :=
  .obj [("kind", .text "excluded"), ("length", .decimal), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_infinite_verdict : verdict odd_infinite = .refused .floatNumber := by decide +kernel

def odd_decimal_before_key : Raw :=
  .obj [("kind", .text "code"), ("kind", .decimal)]

theorem odd_decimal_before_key_verdict : verdict odd_decimal_before_key = .refused .floatNumber := by decide +kernel

def odd_natural_negative : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int (-1)), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_natural_negative_verdict : verdict odd_natural_negative = .refused .badNatural := by decide +kernel

def odd_natural_as_text : Raw :=
  .obj [("kind", .text "excluded"), ("length", .text "4"), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_natural_as_text_verdict : verdict odd_natural_as_text = .refused .badNatural := by decide +kernel

def odd_natural_as_boolean : Raw :=
  .obj [("kind", .text "excluded"), ("length", .bool true), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_natural_as_boolean_verdict : verdict odd_natural_as_boolean = .refused .badNatural := by decide +kernel

def odd_natural_null : Raw :=
  .obj [("kind", .text "excluded"), ("length", .null), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_natural_null_verdict : verdict odd_natural_null = .refused .badNatural := by decide +kernel

def odd_natural_65 : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 65), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "plotkin")]

theorem odd_natural_65_verdict : verdict odd_natural_65 = .refused .tooLarge := by decide +kernel

def odd_natural_60_digits : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 999999999999999999999999999999999999999999999999999999999999),
    ("dimension", .int 2), ("distance", .int 3), ("bound", .text "plotkin")]

theorem odd_natural_60_digits_verdict : verdict odd_natural_60_digits = .refused .tooLarge := by decide +kernel

def odd_bound_unknown : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .text "elias")]

theorem odd_bound_unknown_verdict : verdict odd_bound_unknown = .refused .unknownWord := by decide +kernel

def odd_bound_as_number : Raw :=
  .obj [("kind", .text "excluded"), ("length", .int 4), ("dimension", .int 2), ("distance", .int 3), ("bound",
    .int 3)]

theorem odd_bound_as_number_verdict : verdict odd_bound_as_number = .refused .unknownWord := by decide +kernel

def odd_digit_two : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [.list [.int 2, .int 0, .int 1, .int 0, .int 1, .int 0, .int 1],
    cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word",
    cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_digit_two_verdict : verdict odd_digit_two = .refused .badDigit := by decide +kernel

def odd_digit_negative : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [.list [.int (-1), .int 0, .int 1, .int 0, .int 1, .int 0, .int 1],
    cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word",
    cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_digit_negative_verdict : verdict odd_digit_negative = .refused .badDigit := by decide +kernel

def odd_digit_boolean : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [.list [.bool true, .int 0, .int 1, .int 0, .int 1, .int 0, .int 1],
    cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word",
    cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_digit_boolean_verdict : verdict odd_digit_boolean = .refused .badDigit := by decide +kernel

def odd_digit_text : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", .list [.text "1", .int 1, .int 1,
    .int 0, .int 0, .int 0, .int 0])]

theorem odd_digit_text_verdict : verdict odd_digit_text = .refused .badDigit := by decide +kernel

def odd_matrix_empty : Raw :=
  .obj [("kind", .text "code"), ("checks", .list []), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1,
    1, 1, 0, 0, 0, 0])]

theorem odd_matrix_empty_verdict : verdict odd_matrix_empty = .refused .badShape := by decide +kernel

def odd_matrix_without_columns : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [.list []]), ("dimension", .int 4), ("distance", .int 3), ("word",
    cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_matrix_without_columns_verdict : verdict odd_matrix_without_columns = .refused .badShape := by decide +kernel

def odd_matrix_ragged : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0], cells [0, 0, 0, 1, 1, 1,
    1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_matrix_ragged_verdict : verdict odd_matrix_ragged = .refused .badShape := by decide +kernel

def odd_matrix_flat : Raw :=
  .obj [("kind", .text "code"), ("checks", cells [1, 0, 1]), ("dimension", .int 4), ("distance", .int 3), ("word",
    cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_matrix_flat_verdict : verdict odd_matrix_flat = .refused .badShape := by decide +kernel

def odd_matrix_as_number : Raw :=
  .obj [("kind", .text "code"), ("checks", .int 85), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1,
    1, 1, 0, 0, 0, 0])]

theorem odd_matrix_as_number_verdict : verdict odd_matrix_as_number = .refused .badShape := by decide +kernel

def odd_matrix_33_rows : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1,
    0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1],
    cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0,
    1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1,
    0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0,
    1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1,
    0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0,
    1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1,
    0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [1, 0, 1, 0, 1, 0, 1]]),
    ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 1, 0, 0, 0, 0])]

theorem odd_matrix_33_rows_verdict : verdict odd_matrix_33_rows = .refused .tooLarge := by decide +kernel

def odd_word_too_short : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("dimension", .int 4), ("distance", .int 3), ("word", cells [1, 1, 1])]

theorem odd_word_too_short_verdict : verdict odd_word_too_short = .refused .badShape := by decide +kernel

def odd_search_too_large : Raw :=
  .obj [("kind", .text "code"), ("checks", .list [cells [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], cells [0, 1,
    1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0, 0,
    0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]), ("dimension", .int 11), ("distance", .int 7), ("word", cells [1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem odd_search_too_large_verdict : verdict odd_search_too_large = .refused .tooLarge := by decide +kernel

def odd_widths_differ : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list [cells [1, 1]]), ("dimension", .int 1)]

theorem odd_widths_differ_verdict : verdict odd_widths_differ = .refused .badShape := by decide +kernel

def odd_no_rows_below : Raw :=
  .obj [("kind", .text "complex"), ("X", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("Z", .list []), ("dimension", .int 1)]

theorem odd_no_rows_below_verdict : verdict odd_no_rows_below = .refused .badShape := by decide +kernel

def odd_weights_too_few : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", cells [1]), ("dualWeights",
    .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0, .int 0])]

theorem odd_weights_too_few_verdict : verdict odd_weights_too_few = .refused .badShape := by decide +kernel

def odd_dual_weights_too_few : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 7,
    .int 7, .int 0, .int 0, .int 1]), ("dualWeights", cells [1])]

theorem odd_dual_weights_too_few_verdict : verdict odd_dual_weights_too_few = .refused .badShape := by decide +kernel

def odd_weights_negative : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int (-1), .int 0, .int 0, .int 7,
    .int 7, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0,
    .int 0])]

theorem odd_weights_negative_verdict : verdict odd_weights_negative = .refused .badNatural := by decide +kernel

def odd_weights_huge : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 0, 0, 0, 0, 1, 1], cells [0, 1, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 1, 1, 1]]), ("weights", .list [.int 1000000001, .int 0, .int 0,
    .int 7, .int 7, .int 0, .int 0, .int 1]), ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0,
    .int 0, .int 0])]

theorem odd_weights_huge_verdict : verdict odd_weights_huge = .refused .tooLarge := by decide +kernel

def odd_weights_17_places : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]),
    ("weights", .list [.int 1, .int 0, .int 0, .int 7, .int 7, .int 0, .int 0, .int 1]), ("dualWeights",
    .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0, .int 0])]

theorem odd_weights_17_places_verdict : verdict odd_weights_17_places = .refused .tooLarge := by decide +kernel

def odd_weights_7_rows : Raw :=
  .obj [("kind", .text "weights"), ("generators", .list [cells [1], cells [1], cells [1], cells [1], cells [1],
    cells [1], cells [1]]), ("weights", .list [.int 1, .int 0, .int 0, .int 7, .int 7, .int 0, .int 0, .int 1]),
    ("dualWeights", .list [.int 1, .int 0, .int 0, .int 0, .int 7, .int 0, .int 0, .int 0])]

theorem odd_weights_7_rows_verdict : verdict odd_weights_7_rows = .refused .tooLarge := by decide +kernel

def odd_decode_heavy_error : Raw :=
  .obj [("kind", .text "decode"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("received", cells [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ("error", cells [1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]

theorem odd_decode_heavy_error_verdict : verdict odd_decode_heavy_error = .refused .tooLarge := by decide +kernel

def odd_perfect_heavy : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1,
    0, 0, 1, 0], cells [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], cells [0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], cells [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    1, 1, 1, 0, 1, 1], cells [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1], cells [0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1], cells [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1,
    0, 1, 1, 1, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], cells [0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]]),
    ("radius", .int 4)]

theorem odd_perfect_heavy_verdict : verdict odd_perfect_heavy = .refused .tooLarge := by decide +kernel

def odd_perfect_13_checks : Raw :=
  .obj [("kind", .text "perfect"), ("checks", .list [cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0], cells [1, 1,
    0], cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0],
    cells [1, 1, 0], cells [1, 1, 0], cells [1, 1, 0]]), ("radius", .int 1)]

theorem odd_perfect_13_checks_verdict : verdict odd_perfect_13_checks = .refused .tooLarge := by decide +kernel

def odd_words_of_other_length : Raw :=
  .obj [("kind", .text "optimal"), ("length", .int 8), ("distance", .int 4), ("words", .list [cells [0, 0, 0, 0, 0,
    0, 0], cells [0, 1, 1, 1, 1, 0, 0], cells [1, 0, 1, 1, 0, 1, 0], cells [1, 1, 0, 0, 1, 1, 0], cells [1, 1, 0, 1,
    0, 0, 1], cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("bound",
    .text "plotkin")]

theorem odd_words_of_other_length_verdict : verdict odd_words_of_other_length = .refused .badShape := by decide +kernel

def odd_no_words : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 4), ("distance", .int 3), ("words", .list [])]

theorem odd_no_words_verdict : verdict odd_no_words = .refused .badShape := by decide +kernel

def odd_maximal_9_places : Raw :=
  .obj [("kind", .text "maximal"), ("length", .int 9), ("distance", .int 3), ("words", .list [cells [0, 0, 0, 0],
    cells [1, 1, 1, 1]])]

theorem odd_maximal_9_places_verdict : verdict odd_maximal_9_places = .refused .tooLarge := by decide +kernel

def odd_filling_too_long : Raw :=
  .obj [("kind", .text "filling"), ("Z", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1], cells [0,
    0, 0, 1, 1, 1, 1]]), ("vector", cells [1, 0, 1, 1, 0, 1, 0]), ("filling", cells [1, 0, 1, 0])]

theorem odd_filling_too_long_verdict : verdict odd_filling_too_long = .refused .badShape := by decide +kernel

def odd_product_too_long : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0, 0, 1, 1],
    cells [0, 0, 0, 1, 1, 1, 1]]), ("second", .list [cells [1, 1, 1, 1, 1]]), ("X", .list [cells [1, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], cells [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0], cells [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], cells [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], cells [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], cells [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0], cells [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    cells [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], cells [0, 0, 0,
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1,
    0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
    cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], cells [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1,
    0, 0, 1, 0, 0, 1, 0], cells [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0,
    0, 1]]), ("dimension", .int 4)]

theorem odd_product_too_long_verdict : verdict odd_product_too_long = .refused .tooLarge := by decide +kernel

def odd_product_wrong_width : Raw :=
  .obj [("kind", .text "product"), ("first", .list [cells [1, 1], cells [1, 1]]), ("second", .list [cells [1, 1]]),
    ("X", .list [cells [1, 0, 1, 0, 1, 1, 0, 0], cells [0, 1, 0, 1, 1, 1, 0, 0], cells [1, 0, 1, 0, 0, 0, 1, 1],
    cells [0, 1, 0, 1, 0, 0, 1, 1]]), ("Z", .list [cells [1, 1, 0, 0, 1, 0, 1, 0], cells [1, 1, 0, 0, 0, 1, 0, 1],
    cells [0, 0, 1, 1, 1, 0, 1, 0], cells [0, 0, 1, 1, 0, 1, 0, 1]]), ("dimension", .int 2)]

theorem odd_product_wrong_width_verdict : verdict odd_product_wrong_width = .refused .badShape := by decide +kernel

def odd_field_of_5 : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 5), ("matrix", .list [cells [1, 0, 1, 1], .list [.int 0, .int 1,
    .int 1, .int 2]]), ("rank", .int 2)]

theorem odd_field_of_5_verdict : verdict odd_field_of_5 = .refused .unknownWord := by decide +kernel

def odd_field_as_text : Raw :=
  .obj [("kind", .text "uniform"), ("field", .text "3"), ("matrix", .list [cells [1, 0, 1, 1], .list [.int 0, .int 1,
    .int 1, .int 2]]), ("rank", .int 2)]

theorem odd_field_as_text_verdict : verdict odd_field_as_text = .refused .unknownWord := by decide +kernel

def odd_digit_2_in_binary : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 1], .list [.int 0, .int 1,
    .int 1, .int 2]]), ("rank", .int 2)]

theorem odd_digit_2_in_binary_verdict : verdict odd_digit_2_in_binary = .refused .badDigit := by decide +kernel

def odd_matroid_8_places : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1, 1, 1, 1, 1, 1, 1, 1]]), ("rank",
    .int 1)]

theorem odd_matroid_8_places_verdict : verdict odd_matroid_8_places = .refused .tooLarge := by decide +kernel

def odd_matroid_5_rows : Raw :=
  .obj [("kind", .text "uniform"), ("field", .int 2), ("matrix", .list [cells [1], cells [1], cells [1], cells [1],
    cells [1]]), ("rank", .int 1)]

theorem odd_matroid_5_rows_verdict : verdict odd_matroid_5_rows = .refused .tooLarge := by decide +kernel

def odd_plane_6_points : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0], cells [0, 1, 1, 0, 0,
    1], cells [0, 0, 0, 1, 1, 1]]), ("allLines", .bool true)]

theorem odd_plane_6_points_verdict : verdict odd_plane_6_points = .refused .badShape := by decide +kernel

def odd_lines_as_number : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .int 1)]

theorem odd_lines_as_number_verdict : verdict odd_lines_as_number = .refused .badBoolean := by decide +kernel

def odd_lines_as_text : Raw :=
  .obj [("kind", .text "plane"), ("field", .int 2), ("matrix", .list [cells [1, 0, 1, 0, 1, 0, 1], cells [0, 1, 1, 0,
    0, 1, 1], cells [0, 0, 0, 1, 1, 1, 1]]), ("allLines", .text "true")]

theorem odd_lines_as_text_verdict : verdict odd_lines_as_text = .refused .badBoolean := by decide +kernel

def odd_regular_other_width : Raw :=
  .obj [("kind", .text "regular"), ("binary", .list [cells [1, 1]]), ("ternary", .list [.list [.int 1, .int 2,
    .int 0]])]

theorem odd_regular_other_width_verdict : verdict odd_regular_other_width = .refused .badShape := by decide +kernel

def odd_entry_as_text : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [.list [.text "1", .int 1], .list [.int 1, .int (-1)]]), ("rows",
    cells [0, 1]), ("columns", cells [0, 1]), ("determinant", .int (-2))]

theorem odd_entry_as_text_verdict : verdict odd_entry_as_text = .refused .badInteger := by decide +kernel

def odd_entry_65 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [.list [.int (-65), .int 1], .list [.int 1, .int (-1)]]), ("rows",
    cells [0, 1]), ("columns", cells [0, 1]), ("determinant", .int (-2))]

theorem odd_entry_65_verdict : verdict odd_entry_65 = .refused .tooLarge := by decide +kernel

def odd_determinant_boolean : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", cells [0, 1]),
    ("columns", cells [0, 1]), ("determinant", .bool true)]

theorem odd_determinant_boolean_verdict : verdict odd_determinant_boolean = .refused .badInteger := by decide +kernel

def odd_minor_of_size_6 : Raw :=
  .obj [("kind", .text "minor"), ("matrix", .list [cells [1, 1], .list [.int 1, .int (-1)]]), ("rows", cells [0, 0,
    0, 0, 0, 0]), ("columns", cells [0, 1]), ("determinant", .int (-2))]

theorem odd_minor_of_size_6_verdict : verdict odd_minor_of_size_6 = .refused .tooLarge := by decide +kernel

end CodingHomology.Suite
