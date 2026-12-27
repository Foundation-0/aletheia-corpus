import BioThreshold.Checker
/- Written by verify_bio_threshold.py. The kernel recomputes every verdict. -/
namespace BioThreshold.Suite

/-! ### Genuine certificates -/

def extinction_pair : ExtinctionCert 2 :=
  ⟨#v[#v[1/2, 1/4], #v[1/5, 2/5]],
   #v[1, 1],
   7/10⟩
theorem extinction_pair_verdict : extinction_pair.faults = [] := by decide +kernel
theorem extinction_pair_claim : extinction_pair.Claim := extinction_pair.sound extinction_pair_verdict

def extinction_hub : ExtinctionCert 4 :=
  ⟨#v[#v[0, 1/6, 1/6, 1/6], #v[1/2, 0, 0, 0], #v[1/2, 0, 0, 0], #v[1/2, 0, 0, 0]],
   #v[5, 2, 2, 2],
   3/5⟩
theorem extinction_hub_verdict : extinction_hub.faults = [] := by decide +kernel
theorem extinction_hub_claim : extinction_hub.Claim := extinction_hub.sound extinction_hub_verdict

def extinction_one_way : ExtinctionCert 2 :=
  ⟨#v[#v[1/2, 9], #v[0, 1/2]],
   #v[1, 36],
   3/4⟩
theorem extinction_one_way_verdict : extinction_one_way.faults = [] := by decide +kernel
theorem extinction_one_way_claim : extinction_one_way.Claim := extinction_one_way.sound extinction_one_way_verdict

def outbreak_pair : OutbreakCert 2 :=
  ⟨#v[#v[3/2, 1/4], #v[1/5, 4/5]],
   #v[2, 1],
   6/5⟩
theorem outbreak_pair_verdict : outbreak_pair.faults = [] := by decide +kernel
theorem outbreak_pair_claim : outbreak_pair.Claim := outbreak_pair.sound outbreak_pair_verdict

def outbreak_hub : OutbreakCert 4 :=
  ⟨#v[#v[0, 2/3, 2/3, 2/3], #v[2, 0, 0, 0], #v[2, 0, 0, 0], #v[2, 0, 0, 0]],
   #v[1, 1, 1, 1],
   2⟩
theorem outbreak_hub_verdict : outbreak_hub.faults = [] := by decide +kernel
theorem outbreak_hub_claim : outbreak_hub.Claim := outbreak_hub.sound outbreak_hub_verdict

def outbreak_one_way : OutbreakCert 2 :=
  ⟨#v[#v[3, 1], #v[0, 1/2]],
   #v[1, 0],
   3⟩
theorem outbreak_one_way_verdict : outbreak_one_way.faults = [] := by decide +kernel
theorem outbreak_one_way_claim : outbreak_one_way.Claim := outbreak_one_way.sound outbreak_one_way_verdict

def uniform_hubs : UniformCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[10, 1],
   109/19,
   90/109⟩
theorem uniform_hubs_verdict : uniform_hubs.faults = [] := by decide +kernel
theorem uniform_hubs_claim : uniform_hubs.Claim := uniform_hubs.sound uniform_hubs_verdict

def uniform_star : UniformCert 4 :=
  ⟨#v[#v[0, 1, 1, 1], #v[3, 0, 0, 0], #v[3, 0, 0, 0], #v[3, 0, 0, 0]],
   #v[3, 1, 1, 1],
   3,
   2/3⟩
theorem uniform_star_verdict : uniform_star.faults = [] := by decide +kernel
theorem uniform_star_claim : uniform_star.Claim := uniform_star.sound uniform_star_verdict

def uniform_age : UniformCert 3 :=
  ⟨#v[#v[6/5, 2/5, 1/5], #v[2/5, 1, 2/5], #v[2/5, 3/5, 7/5]],
   #v[1, 1, 1],
   2,
   1/2⟩
theorem uniform_age_verdict : uniform_age.faults = [] := by decide +kernel
theorem uniform_age_claim : uniform_age.Claim := uniform_age.sound uniform_age_verdict

def targeted_hubs : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   91/100,
   9/10,
   900/109⟩
theorem targeted_hubs_verdict : targeted_hubs.faults = [] := by decide +kernel
theorem targeted_hubs_claim : targeted_hubs.Claim := targeted_hubs.sound targeted_hubs_verdict

def targeted_three : TargetedCert 3 :=
  ⟨#v[#v[432/235, 36/47, 36/235], #v[144/47, 60/47, 12/47], #v[108/47, 45/47, 9/47]],
   #v[1, 4, 15],
   #v[1, 113/300, 0],
   #v[36/5, 3, 3/5],
   [(47/15, #v[12/47, 20/47, 15/47], #v[36/5, 3, 3/5])],
   #v[119/25, 0, 0],
   #v[12/47, 20/47, 15/47],
   777/235,
   188/75,
   37/15,
   10840/777⟩
theorem targeted_three_verdict : targeted_three.faults = [] := by decide +kernel
theorem targeted_three_claim : targeted_three.Claim := targeted_three.sound targeted_three_verdict

def targeted_two_towns : TargetedCert 2 :=
  ⟨#v[#v[3, 1/10], #v[1/10, 2]],
   #v[2, 5],
   #v[7/10, 14/25],
   #v[1, 1],
   [(2/3, #v[3, 0], #v[1, 0]), (5/2, #v[0, 2], #v[0, 1])],
   #v[0, 0],
   #v[10, 1],
   3,
   21/5,
   23/6,
   14/3⟩
theorem targeted_two_towns_verdict : targeted_two_towns.faults = [] := by decide +kernel
theorem targeted_two_towns_claim : targeted_two_towns.Claim := targeted_two_towns.sound targeted_two_towns_verdict

def star_nine : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   1,
   3,
   8/9,
   20/3⟩
theorem star_nine_verdict : star_nine.faults = [] := by decide +kernel
theorem star_nine_claim : star_nine.Claim := star_nine.sound star_nine_verdict

def star_mixed : StarCert 3 :=
  ⟨#v[2, 1/2, 1],
   #v[1, 2, 1],
   #v[3, 2, 1, 5],
   1,
   2,
   9/4,
   11/2⟩
theorem star_mixed_verdict : star_mixed.faults = [] := by decide +kernel
theorem star_mixed_claim : star_mixed.Claim := star_mixed.sound star_mixed_verdict

/-! ### Tampered certificates -/

def bad_extinction_entry : ExtinctionCert 2 :=
  ⟨#v[#v[1/2, -1/4], #v[1/5, 2/5]],
   #v[1, 1],
   7/10⟩
theorem bad_extinction_entry_verdict : bad_extinction_entry.faults = [.entryNegative] := by decide +kernel

def bad_extinction_weight : ExtinctionCert 2 :=
  ⟨#v[#v[1/2, 9], #v[0, 1/2]],
   #v[1, 0],
   3/4⟩
theorem bad_extinction_weight_verdict : bad_extinction_weight.faults = [.weightNotPositive, .witnessFails] := by decide +kernel

def bad_extinction_factor : ExtinctionCert 2 :=
  ⟨#v[#v[1/2, 1/4], #v[1/5, 2/5]],
   #v[1, 1],
   1⟩
theorem bad_extinction_factor_verdict : bad_extinction_factor.faults = [.factorRange] := by decide +kernel

def bad_extinction_greedy : ExtinctionCert 4 :=
  ⟨#v[#v[0, 1/6, 1/6, 1/6], #v[1/2, 0, 0, 0], #v[1/2, 0, 0, 0], #v[1/2, 0, 0, 0]],
   #v[5, 2, 2, 2],
   1/2⟩
theorem bad_extinction_greedy_verdict : bad_extinction_greedy.faults = [.witnessFails] := by decide +kernel

def bad_outbreak_entry : OutbreakCert 2 :=
  ⟨#v[#v[3, 1], #v[0, -1/2]],
   #v[1, 0],
   3⟩
theorem bad_outbreak_entry_verdict : bad_outbreak_entry.faults = [.entryNegative] := by decide +kernel

def bad_outbreak_profile : OutbreakCert 2 :=
  ⟨#v[#v[3/2, 1/4], #v[1/5, 4/5]],
   #v[2, -1],
   6/5⟩
theorem bad_outbreak_profile_verdict : bad_outbreak_profile.faults = [.weightNegative] := by decide +kernel

def bad_outbreak_zero : OutbreakCert 2 :=
  ⟨#v[#v[3/2, 1/4], #v[1/5, 4/5]],
   #v[0, 0],
   6/5⟩
theorem bad_outbreak_zero_verdict : bad_outbreak_zero.faults = [.weightZero] := by decide +kernel

def bad_outbreak_factor : OutbreakCert 4 :=
  ⟨#v[#v[0, 2/3, 2/3, 2/3], #v[2, 0, 0, 0], #v[2, 0, 0, 0], #v[2, 0, 0, 0]],
   #v[1, 1, 1, 1],
   1⟩
theorem bad_outbreak_factor_verdict : bad_outbreak_factor.faults = [.factorRange] := by decide +kernel

def bad_outbreak_greedy : OutbreakCert 2 :=
  ⟨#v[#v[3, 1], #v[0, 1/2]],
   #v[1, 0],
   4⟩
theorem bad_outbreak_greedy_verdict : bad_outbreak_greedy.faults = [.witnessFails] := by decide +kernel

def bad_uniform_entry : UniformCert 3 :=
  ⟨#v[#v[-6/5, 2/5, 1/5], #v[2/5, 1, 2/5], #v[2/5, 3/5, 7/5]],
   #v[1, 1, 1],
   2,
   1/2⟩
theorem bad_uniform_entry_verdict : bad_uniform_entry.faults = [.entryNegative, .eigenFails] := by decide +kernel

def bad_uniform_weight : UniformCert 4 :=
  ⟨#v[#v[0, 1, 1, 1], #v[3, 0, 0, 0], #v[3, 0, 0, 0], #v[3, 0, 0, 0]],
   #v[0, 0, 0, 0],
   3,
   2/3⟩
theorem bad_uniform_weight_verdict : bad_uniform_weight.faults = [.weightNotPositive] := by decide +kernel

def bad_uniform_vector : UniformCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[9, 1],
   109/19,
   90/109⟩
theorem bad_uniform_vector_verdict : bad_uniform_vector.faults = [.eigenFails] := by decide +kernel

def bad_uniform_threshold : UniformCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[10, 1],
   109/19,
   4/5⟩
theorem bad_uniform_threshold_verdict : bad_uniform_threshold.faults = [.thresholdMismatch] := by decide +kernel

def bad_uniform_small : UniformCert 4 :=
  ⟨#v[#v[0, 1/3, 1/3, 1/3], #v[1, 0, 0, 0], #v[1, 0, 0, 0], #v[1, 0, 0, 0]],
   #v[1, 1/3, 1/3, 1/3],
   1,
   0⟩
theorem bad_uniform_small_verdict : bad_uniform_small.faults = [.noOutbreak] := by decide +kernel

def bad_targeted_entry : TargetedCert 2 :=
  ⟨#v[#v[3, -1/10], #v[1/10, 2]],
   #v[2, 5],
   #v[7/10, 14/25],
   #v[1, 1],
   [(2/3, #v[3, 0], #v[1, 0]), (5/2, #v[0, 2], #v[0, 1])],
   #v[0, 0],
   #v[10, 1],
   3,
   21/5,
   23/6,
   14/3⟩
theorem bad_targeted_entry_verdict : bad_targeted_entry.faults = [.entryNegative, .minorantFails, .growthFails] := by decide +kernel

def bad_targeted_size : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 0],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   91/100,
   9/10,
   900/109⟩
theorem bad_targeted_size_verdict : bad_targeted_size.faults = [.sizeNotPositive, .dualFails, .uniformMismatch] := by decide +kernel

def bad_targeted_cover : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[11/10, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   11/10,
   9/10,
   900/109⟩
theorem bad_targeted_cover_verdict : bad_targeted_cover.faults = [.allocationRange] := by decide +kernel

def bad_targeted_weight : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[0, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   91/100,
   9/10,
   900/109⟩
theorem bad_targeted_weight_verdict : bad_targeted_weight.faults = [.weightNotPositive, .witnessFails] := by decide +kernel

def bad_targeted_too_few : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[9/10, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   9/10,
   9/10,
   900/109⟩
theorem bad_targeted_too_few_verdict : bad_targeted_too_few.faults = [.witnessFails] := by decide +kernel

def bad_targeted_minorant : TargetedCert 2 :=
  ⟨#v[#v[3, 1/10], #v[1/10, 2]],
   #v[2, 5],
   #v[7/10, 14/25],
   #v[1, 1],
   [(2/3, #v[4, 0], #v[1, 0]), (5/2, #v[0, 2], #v[0, 1])],
   #v[0, 0],
   #v[10, 1],
   3,
   21/5,
   23/6,
   14/3⟩
theorem bad_targeted_minorant_verdict : bad_targeted_minorant.faults = [.minorantFails, .dualFails, .floorMismatch] := by decide +kernel

def bad_targeted_multiplier : TargetedCert 2 :=
  ⟨#v[#v[3, 1/10], #v[1/10, 2]],
   #v[2, 5],
   #v[7/10, 14/25],
   #v[1, 1],
   [(-2/3, #v[3, 0], #v[1, 0]), (5/2, #v[0, 2], #v[0, 1])],
   #v[0, 0],
   #v[10, 1],
   3,
   21/5,
   23/6,
   14/3⟩
theorem bad_targeted_multiplier_verdict : bad_targeted_multiplier.faults = [.multiplierNegative, .floorMismatch] := by decide +kernel

def bad_targeted_slack : TargetedCert 3 :=
  ⟨#v[#v[432/235, 36/47, 36/235], #v[144/47, 60/47, 12/47], #v[108/47, 45/47, 9/47]],
   #v[1, 4, 15],
   #v[1, 113/300, 0],
   #v[36/5, 3, 3/5],
   [(47/15, #v[12/47, 20/47, 15/47], #v[36/5, 3, 3/5])],
   #v[0, 0, 0],
   #v[12/47, 20/47, 15/47],
   777/235,
   188/75,
   37/15,
   10840/777⟩
theorem bad_targeted_slack_verdict : bad_targeted_slack.faults = [.dualFails, .floorMismatch] := by decide +kernel

def bad_targeted_growth : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   6,
   91/100,
   9/10,
   900/109⟩
theorem bad_targeted_growth_verdict : bad_targeted_growth.faults = [.growthFails, .uniformMismatch] := by decide +kernel

def bad_targeted_profile : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[0, 0],
   109/19,
   91/100,
   9/10,
   900/109⟩
theorem bad_targeted_profile_verdict : bad_targeted_profile.faults = [.weightZero] := by decide +kernel

def bad_targeted_doses : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   1/2,
   9/10,
   900/109⟩
theorem bad_targeted_doses_verdict : bad_targeted_doses.faults = [.doseMismatch] := by decide +kernel

def bad_targeted_floor : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 0],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   91/100,
   19/20,
   900/109⟩
theorem bad_targeted_floor_verdict : bad_targeted_floor.faults = [.floorMismatch] := by decide +kernel

def bad_targeted_uniform : TargetedCert 3 :=
  ⟨#v[#v[432/235, 36/47, 36/235], #v[144/47, 60/47, 12/47], #v[108/47, 45/47, 9/47]],
   #v[1, 4, 15],
   #v[1, 113/300, 0],
   #v[36/5, 3, 3/5],
   [(47/15, #v[12/47, 20/47, 15/47], #v[36/5, 3, 3/5])],
   #v[119/25, 0, 0],
   #v[12/47, 20/47, 15/47],
   777/235,
   188/75,
   37/15,
   20⟩
theorem bad_targeted_uniform_verdict : bad_targeted_uniform.faults = [.uniformMismatch] := by decide +kernel

def bad_targeted_wasteful : TargetedCert 2 :=
  ⟨#v[#v[100/19, 10/19], #v[90/19, 9/19]],
   #v[1, 9],
   #v[91/100, 1],
   #v[10, 1],
   [(19/100, #v[10/19, 9/19], #v[10, 1])],
   #v[0, 0],
   #v[10/19, 9/19],
   109/19,
   991/100,
   9/10,
   900/109⟩
theorem bad_targeted_wasteful_verdict : bad_targeted_wasteful.faults = [.notCheaper] := by decide +kernel

def bad_star_rate : StarCert 3 :=
  ⟨#v[2, 1/2, -1],
   #v[1, 2, -1],
   #v[3, 2, 1, 5],
   1,
   2,
   9/4,
   11/2⟩
theorem bad_star_rate_verdict : bad_star_rate.faults = [.rateNegative] := by decide +kernel

def bad_star_size : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   1,
   3,
   0,
   6⟩
theorem bad_star_size_verdict : bad_star_size.faults = [.sizeNotPositive] := by decide +kernel

def bad_star_root : StarCert 3 :=
  ⟨#v[2, 1/2, 1],
   #v[1, 2, 1],
   #v[3, 2, 1, 5],
   1,
   3,
   9/4,
   11/2⟩
theorem bad_star_root_verdict : bad_star_root.faults = [.rootMismatch, .floorMismatch, .uniformMismatch] := by decide +kernel

def bad_star_quiet : StarCert 3 :=
  ⟨#v[2, 1/2, 1],
   #v[1, 2, 1],
   #v[3, 2, 1, 5],
   1,
   -2,
   9/4,
   33/2⟩
theorem bad_star_quiet_verdict : bad_star_quiet.faults = [.noOutbreak] := by decide +kernel

def bad_star_leaf : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[1, 1, 1, 1, 1/2, 1, 1, 1, 1, 1],
   1,
   3,
   8/9,
   19/3⟩
theorem bad_star_leaf_verdict : bad_star_leaf.faults = [.multiplierFails] := by decide +kernel

def bad_star_hub : StarCert 3 :=
  ⟨#v[2, 1/2, 1],
   #v[1, 2, 1],
   #v[5, 2, 1, 5],
   1,
   2,
   15/4,
   13/2⟩
theorem bad_star_hub_verdict : bad_star_hub.faults = [.hubTooLarge] := by decide +kernel

def bad_star_floor : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   1,
   3,
   1,
   20/3⟩
theorem bad_star_floor_verdict : bad_star_floor.faults = [.floorMismatch] := by decide +kernel

def bad_star_uniform : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   1,
   3,
   8/9,
   7⟩
theorem bad_star_uniform_verdict : bad_star_uniform.faults = [.uniformMismatch] := by decide +kernel

def bad_star_large_hub : StarCert 9 :=
  ⟨#v[1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
   #v[3, 3, 3, 3, 3, 3, 3, 3, 3],
   #v[100, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   1,
   3,
   800/9,
   218/3⟩
theorem bad_star_large_hub_verdict : bad_star_large_hub.faults = [.hubTooLarge, .notCheaper] := by decide +kernel

end BioThreshold.Suite
