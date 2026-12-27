import PackingGyroFab.Checker
/- Written by python/test_packing_gyro_fab.py. The kernel recomputes every verdict. -/
namespace PackingGyroFab.Suite

/-! ### Genuine certificates -/

def unit_golden : UnitCert :=
  ⟨⟨0, 1⟩, ⟨-1, 1⟩, -1⟩
theorem unit_golden_verdict : unit_golden.faults = [] := by decide +kernel
theorem unit_golden_claim : unit_golden.Claim := unit_golden.sound unit_golden_verdict

def unit_tenth : UnitCert :=
  ⟨⟨34, 55⟩, ⟨89, -55⟩, 1⟩
theorem unit_tenth_verdict : unit_tenth.faults = [] := by decide +kernel
theorem unit_tenth_claim : unit_tenth.Claim := unit_tenth.sound unit_tenth_verdict

def unit_minus_seventh : UnitCert :=
  ⟨⟨-8, -13⟩, ⟨21, -13⟩, -1⟩
theorem unit_minus_seventh_verdict : unit_minus_seventh.faults = [] := by decide +kernel
theorem unit_minus_seventh_claim : unit_minus_seventh.Claim := unit_minus_seventh.sound unit_minus_seventh_verdict

def miss_golden_worst : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, 2, 1, ⟨3/2, -1/2⟩, 2/5, true⟩
theorem miss_golden_worst_verdict : miss_golden_worst.faults = [] := by decide +kernel
theorem miss_golden_worst_claim : miss_golden_worst.Claim := miss_golden_worst.sound miss_golden_worst_verdict

def miss_golden_late : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, 377, 233, ⟨-121393/2, 54289/2⟩, 9/20, true⟩
theorem miss_golden_late_verdict : miss_golden_late.faults = [] := by decide +kernel
theorem miss_golden_late_claim : miss_golden_late.Claim := miss_golden_late.sound miss_golden_late_verdict

def miss_golden_never : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, 34, 21, ⟨987/2, -441/2⟩, 9/25, false⟩
theorem miss_golden_never_verdict : miss_golden_never.faults = [] := by decide +kernel
theorem miss_golden_never_claim : miss_golden_never.Claim := miss_golden_never.sound miss_golden_never_verdict

def miss_root_two : MissCert 2 :=
  ⟨⟨0, 1⟩, 577, 408, ⟨235416, -166464⟩, 9/25, true⟩
theorem miss_root_two_verdict : miss_root_two.faults = [] := by decide +kernel
theorem miss_root_two_claim : miss_root_two.Claim := miss_root_two.sound miss_root_two_verdict

def miss_root_three : MissCert 3 :=
  ⟨⟨0, 1⟩, 7, 4, ⟨28, -16⟩, 3/10, true⟩
theorem miss_root_three_verdict : miss_root_three.faults = [] := by decide +kernel
theorem miss_root_three_claim : miss_root_three.Claim := miss_root_three.sound miss_root_three_verdict

def miss_fraction : MissCert 5 :=
  ⟨⟨3/8, 0⟩, 3, 8, ⟨0, 0⟩, 1/1000, true⟩
theorem miss_fraction_verdict : miss_fraction.faults = [] := by decide +kernel
theorem miss_fraction_claim : miss_fraction.Claim := miss_fraction.sound miss_fraction_verdict

def floor_none : FloorCert :=
  ⟨9/25, 0, true⟩
theorem floor_none_verdict : floor_none.faults = [] := by decide +kernel
theorem floor_none_claim : floor_none.Claim := floor_none.sound floor_none_verdict

def floor_middle : FloorCert :=
  ⟨2/5, 1, true⟩
theorem floor_middle_verdict : floor_middle.faults = [] := by decide +kernel
theorem floor_middle_claim : floor_middle.Claim := floor_middle.sound floor_middle_verdict

def floor_tight : FloorCert :=
  ⟨11/25, 3, true⟩
theorem floor_tight_verdict : floor_tight.faults = [] := by decide +kernel
theorem floor_tight_claim : floor_tight.Claim := floor_tight.sound floor_tight_verdict

def floor_low : FloorCert :=
  ⟨1/3, 0, false⟩
theorem floor_low_verdict : floor_low.faults = [] := by decide +kernel
theorem floor_low_claim : floor_low.Claim := floor_low.sound floor_low_verdict

def gaps_golden_eight : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 8, 5, 3, ⟨-11/2, 5/2⟩, ⟨7/2, -3/2⟩, ⟨3, 5, 0⟩⟩
theorem gaps_golden_eight_verdict : gaps_golden_eight.faults = [] := by decide +kernel
theorem gaps_golden_eight_claim : gaps_golden_eight.Claim := gaps_golden_eight.sound gaps_golden_eight_verdict

def gaps_golden_nine : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 9, 5, 8, ⟨-11/2, 5/2⟩, ⟨9, -4⟩, ⟨4, 1, 4⟩⟩
theorem gaps_golden_nine_verdict : gaps_golden_nine.faults = [] := by decide +kernel
theorem gaps_golden_nine_claim : gaps_golden_nine.Claim := gaps_golden_nine.sound gaps_golden_nine_verdict

def gaps_golden_seventeen : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 17, 13, 8, ⟨-29/2, 13/2⟩, ⟨9, -4⟩, ⟨4, 9, 4⟩⟩
theorem gaps_golden_seventeen_verdict : gaps_golden_seventeen.faults = [] := by decide +kernel
theorem gaps_golden_seventeen_claim : gaps_golden_seventeen.Claim := gaps_golden_seventeen.sound gaps_golden_seventeen_verdict

def gaps_fibonacci_fraction : GapsCert 5 :=
  ⟨⟨5/13, 0⟩, 8, 3, 5, ⟨2/13, 0⟩, ⟨1/13, 0⟩, ⟨5, 3, 0⟩⟩
theorem gaps_fibonacci_fraction_verdict : gaps_fibonacci_fraction.faults = [] := by decide +kernel
theorem gaps_fibonacci_fraction_claim : gaps_fibonacci_fraction.Claim := gaps_fibonacci_fraction.sound gaps_fibonacci_fraction_verdict

def gaps_equal : GapsCert 5 :=
  ⟨⟨1/7, 0⟩, 7, 1, 6, ⟨1/7, 0⟩, ⟨1/7, 0⟩, ⟨6, 1, 0⟩⟩
theorem gaps_equal_verdict : gaps_equal.faults = [] := by decide +kernel
theorem gaps_equal_claim : gaps_equal.Claim := gaps_equal.sound gaps_equal_verdict

def gaps_root_two : GapsCert 2 :=
  ⟨⟨-1, 1⟩, 6, 5, 2, ⟨-7, 5⟩, ⟨3, -2⟩, ⟨1, 4, 1⟩⟩
theorem gaps_root_two_verdict : gaps_root_two.faults = [] := by decide +kernel
theorem gaps_root_two_claim : gaps_root_two.Claim := gaps_root_two.sound gaps_root_two_verdict

def gaps_root_three : GapsCert 3 :=
  ⟨⟨-1, 1⟩, 10, 7, 4, ⟨-12, 7⟩, ⟨7, -4⟩, ⟨3, 6, 1⟩⟩
theorem gaps_root_three_verdict : gaps_root_three.faults = [] := by decide +kernel
theorem gaps_root_three_claim : gaps_root_three.Claim := gaps_root_three.sound gaps_root_three_verdict

/-! ### Tampered certificates -/

def bad_unit_norm : UnitCert :=
  ⟨⟨0, 1⟩, ⟨-1, 1⟩, 1⟩
theorem bad_unit_norm_verdict : bad_unit_norm.faults = [.normMismatch] := by decide +kernel

def bad_unit_norm_five : UnitCert :=
  ⟨⟨2, 1⟩, ⟨3, -1⟩, 5⟩
theorem bad_unit_norm_five_verdict : bad_unit_norm_five.faults = [.normNotUnit, .inverseFails] := by decide +kernel

def bad_unit_sign : UnitCert :=
  ⟨⟨0, 1⟩, ⟨1, -1⟩, -1⟩
theorem bad_unit_sign_verdict : bad_unit_sign.faults = [.inverseFails] := by decide +kernel

def bad_miss_exact : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, 2, 1, ⟨0, 0⟩, 2/5, true⟩
theorem bad_miss_exact_verdict : bad_miss_exact.faults = [.missMismatch] := by decide +kernel

def bad_miss_verdict : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, 34, 21, ⟨987/2, -441/2⟩, 9/25, true⟩
theorem bad_miss_verdict_verdict : bad_miss_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_miss_negative : MissCert 5 :=
  ⟨⟨1/2, 1/2⟩, -2, -1, ⟨-3/2, 1/2⟩, 2/5, true⟩
theorem bad_miss_negative_verdict : bad_miss_negative.faults = [.denominatorNotPositive] := by decide +kernel

def bad_floor_zero : FloorCert :=
  ⟨0, 0, false⟩
theorem bad_floor_zero_verdict : bad_floor_zero.faults = [.boundNotPositive] := by decide +kernel

def bad_floor_half : FloorCert :=
  ⟨1/2, 1, true⟩
theorem bad_floor_half_verdict : bad_floor_half.faults = [.boundTooLarge, .largestTooSmall] := by decide +kernel

def bad_floor_early : FloorCert :=
  ⟨11/25, 2, true⟩
theorem bad_floor_early_verdict : bad_floor_early.faults = [.largestTooSmall] := by decide +kernel

def bad_floor_verdict : FloorCert :=
  ⟨1/3, 0, true⟩
theorem bad_floor_verdict_verdict : bad_floor_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_gaps_angle : GapsCert 5 :=
  ⟨⟨8/7, 0⟩, 7, 1, 6, ⟨1/7, 0⟩, ⟨1/7, 0⟩, ⟨6, 1, 0⟩⟩
theorem bad_gaps_angle_verdict : bad_gaps_angle.faults = [.angleOutside] := by decide +kernel

def bad_gaps_return : GapsCert 5 :=
  ⟨⟨1/7, 0⟩, 8, 1, 6, ⟨1/7, 0⟩, ⟨1/7, 0⟩, ⟨7, 2, 0⟩⟩
theorem bad_gaps_return_verdict : bad_gaps_return.faults = [.pointRepeated, .firstNotNearest] := by decide +kernel

def bad_gaps_itself : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 8, 0, 3, ⟨0, 0⟩, ⟨7/2, -3/2⟩, ⟨8, 5, 0⟩⟩
theorem bad_gaps_itself_verdict : bad_gaps_itself.faults = [.neighbourOutside] := by decide +kernel

def bad_gaps_first : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 8, 2, 3, ⟨-2, 1⟩, ⟨7/2, -3/2⟩, ⟨6, 5, 0⟩⟩
theorem bad_gaps_first_verdict : bad_gaps_first.faults = [.firstNotNearest] := by decide +kernel

def bad_gaps_last : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 8, 5, 1, ⟨-11/2, 5/2⟩, ⟨3/2, -1/2⟩, ⟨3, 7, 0⟩⟩
theorem bad_gaps_last_verdict : bad_gaps_last.faults = [.lastNotNearest] := by decide +kernel

def bad_gaps_length : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 9, 5, 8, ⟨1/9, 0⟩, ⟨9, -4⟩, ⟨4, 1, 4⟩⟩
theorem bad_gaps_length_verdict : bad_gaps_length.faults = [.gapMismatch] := by decide +kernel

def bad_gaps_count : GapsCert 5 :=
  ⟨⟨-1/2, 1/2⟩, 9, 5, 8, ⟨-11/2, 5/2⟩, ⟨9, -4⟩, ⟨5, 4, 0⟩⟩
theorem bad_gaps_count_verdict : bad_gaps_count.faults = [.countMismatch] := by decide +kernel

end PackingGyroFab.Suite
