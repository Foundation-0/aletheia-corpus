import EqTransport.Checker
/- Written by python/test_eq_transport.py. The kernel recomputes every verdict. -/
namespace EqTransport.Suite

/-! ### Genuine certificates -/

def precision_best : PrecisionCert 4 :=
  ⟨#v[#v[0, 3, 1, 0], #v[1, 0, 2, 1], #v[2, 1, 0, 1], #v[0, 1, 2, 0]],
   #v[13/59, 17/59, 35/118, 23/118],
   #v[#v[0, 11/28, -11/24, 0], #v[-11/28, 0, 33/103, 11/57], #v[11/24, -33/103, 0, -11/81], #v[0, -11/57, 11/81, 0]],
   114605513/261870084,
   114605513/261870084,
   114605513/130935042,
   true⟩
theorem precision_best_verdict : precision_best.faults = [] := by decide +kernel
theorem precision_best_claim : precision_best.Claim := precision_best.sound precision_best_verdict

def precision_turns : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, -1], #v[-1, 0, 1], #v[1, -1, 0]],
   1,
   3,
   2/3,
   true⟩
theorem precision_turns_verdict : precision_turns.faults = [] := by decide +kernel
theorem precision_turns_claim : precision_turns.Claim := precision_turns.sound precision_turns_verdict

def precision_one_edge : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, 0], #v[0, 0, 0]],
   1/3,
   1,
   2/3,
   false⟩
theorem precision_one_edge_verdict : precision_one_edge.faults = [] := by decide +kernel
theorem precision_one_edge_claim : precision_one_edge.Claim := precision_one_edge.sound precision_one_edge_verdict

def precision_blind : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, -1], #v[0, 1, 0]],
   0,
   2,
   2/3,
   false⟩
theorem precision_blind_verdict : precision_blind.faults = [] := by decide +kernel
theorem precision_blind_claim : precision_blind.Claim := precision_blind.sound precision_blind_verdict

def precision_balanced : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   #v[#v[0, 1, 3], #v[-1, 0, 2], #v[-3, -2, 0]],
   0,
   53/3,
   0,
   true⟩
theorem precision_balanced_verdict : precision_balanced.faults = [] := by decide +kernel
theorem precision_balanced_claim : precision_balanced.Claim := precision_balanced.sound precision_balanced_verdict

def response_balanced : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[5/6, -1/3, -1/2], #v[-1/3, 4/3, -1], #v[-1/2, -1, 3/2]],
   true⟩
theorem response_balanced_verdict : response_balanced.faults = [] := by decide +kernel
theorem response_balanced_claim : response_balanced.Claim := response_balanced.sound response_balanced_verdict

def response_hidden : ResponseCert 4 :=
  ⟨#v[#v[0, 2, 1, 0], #v[1, 0, 0, 1], #v[1, 0, 0, 4], #v[0, 1, 2, 0]],
   #v[1/6, 1/3, 1/6, 1/3],
   #v[0, 0, 0, 1],
   #v[true, true, true, false],
   #v[#v[1, 0, 0, 0], #v[0, 1, 0, 1/3], #v[0, 0, 1, 2/3], #v[0, 0, 0, 0]],
   #v[#v[1/2, -1/3, -1/6, 0], #v[-1/3, 5/9, -2/9, 0], #v[-1/6, -2/9, 7/18, 0], #v[0, 0, 0, 0]],
   true⟩
theorem response_hidden_verdict : response_hidden.faults = [] := by decide +kernel
theorem response_hidden_claim : response_hidden.Claim := response_hidden.sound response_hidden_verdict

def response_tree : ResponseCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[2, 0, 1, 3], #v[0, 1, 0, 0], #v[0, 4, 0, 0]],
   #v[8/19, 4/19, 4/19, 3/19],
   #v[0, 0, 1, 1],
   #v[true, false, true, true],
   #v[#v[1, 1/3, 0, 0], #v[0, 0, 0, 0], #v[0, 1/6, 1, 0], #v[0, 1/2, 0, 1]],
   #v[#v[16/57, 0, -4/57, -4/19], #v[0, 0, 0, 0], #v[-4/57, 0, 10/57, -2/19], #v[-4/19, 0, -2/19, 6/19]],
   true⟩
theorem response_tree_verdict : response_tree.faults = [] := by decide +kernel
theorem response_tree_claim : response_tree.Claim := response_tree.sound response_tree_verdict

def response_driven : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[1, -1/3, -2/3], #v[-2/3, 1, -1/3], #v[-1/3, -2/3, 1]],
   false⟩
theorem response_driven_verdict : response_driven.faults = [] := by decide +kernel
theorem response_driven_claim : response_driven.Claim := response_driven.sound response_driven_verdict

def response_driven_two : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, false],
   #v[#v[1, 0, 1/3], #v[0, 1, 2/3], #v[0, 0, 0]],
   #v[#v[7/9, -7/9, 0], #v[-7/9, 7/9, 0], #v[0, 0, 0]],
   true⟩
theorem response_driven_two_verdict : response_driven_two.faults = [] := by decide +kernel
theorem response_driven_two_claim : response_driven_two.Claim := response_driven_two.sound response_driven_two_verdict

def response_driven_hidden : ResponseCert 4 :=
  ⟨#v[#v[0, 3, 1, 0], #v[1, 0, 2, 1], #v[2, 1, 0, 1], #v[0, 1, 2, 0]],
   #v[13/59, 17/59, 35/118, 23/118],
   #v[0, 0, 0, 1],
   #v[true, true, true, false],
   #v[#v[1, 0, 0, 0], #v[0, 1, 0, 34/69], #v[0, 0, 1, 35/69], #v[0, 0, 0, 0]],
   #v[#v[52/59, -17/59, -35/59, 0], #v[-39/59, 187/177, -70/177, 0], #v[-13/59, -136/177, 175/177, 0], #v[0, 0, 0, 0]],
   false⟩
theorem response_driven_hidden_verdict : response_driven_hidden.faults = [] := by decide +kernel
theorem response_driven_hidden_claim : response_driven_hidden.Claim := response_driven_hidden.sound response_driven_hidden_verdict

/-! ### Tampered certificates -/

def bad_precision_negative : PrecisionCert 4 :=
  ⟨#v[#v[0, 3, 1, -23], #v[1, 0, 2, 1], #v[2, 1, 0, 1], #v[-26, 1, 2, 0]],
   #v[13/59, 17/59, 35/118, 23/118],
   #v[#v[0, 11/28, -11/24, 0], #v[-11/28, 0, 33/103, 11/57], #v[11/24, -33/103, 0, -11/81], #v[0, -11/57, 11/81, 0]],
   114605513/261870084,
   114605513/261870084,
   114605513/130935042,
   true⟩
theorem bad_precision_negative_verdict : bad_precision_negative.faults = [.rateNegative] := by decide +kernel

def bad_precision_one_way : PrecisionCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, -1], #v[-1, 0, 1], #v[1, -1, 0]],
   1,
   1,
   2,
   true⟩
theorem bad_precision_one_way_verdict : bad_precision_one_way.faults = [.jumpNotUndoable] := by decide +kernel

def bad_precision_empty : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[0, 0, 0],
   #v[#v[0, 1, 3], #v[-1, 0, 2], #v[-3, -2, 0]],
   0,
   0,
   0,
   true⟩
theorem bad_precision_empty_verdict : bad_precision_empty.faults = [.weightNotPositive] := by decide +kernel

def bad_precision_moving : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 3], #v[-1, 0, 2], #v[-3, -2, 0]],
   3,
   59/3,
   46/45,
   false⟩
theorem bad_precision_moving_verdict : bad_precision_moving.faults = [.notSteady] := by decide +kernel

def bad_precision_count : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, -1], #v[1, 0, 1], #v[1, -1, 0]],
   1,
   3,
   2/3,
   true⟩
theorem bad_precision_count_verdict : bad_precision_count.faults = [.countAsymmetric] := by decide +kernel

def bad_precision_current : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, 0], #v[0, 0, 0]],
   1/2,
   1,
   2/3,
   false⟩
theorem bad_precision_current_verdict : bad_precision_current.faults = [.currentMismatch] := by decide +kernel

def bad_precision_variance : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, 0], #v[0, 0, 0]],
   1/3,
   2,
   2/3,
   false⟩
theorem bad_precision_variance_verdict : bad_precision_variance.faults = [.varianceMismatch] := by decide +kernel

def bad_precision_loss : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, 0], #v[0, 0, 0]],
   1/3,
   1,
   1,
   false⟩
theorem bad_precision_loss_verdict : bad_precision_loss.faults = [.lossMismatch] := by decide +kernel

def bad_precision_verdict : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, 0], #v[-1, 0, 0], #v[0, 0, 0]],
   1/3,
   1,
   2/3,
   true⟩
theorem bad_precision_verdict_verdict : bad_precision_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_precision_beats_bound : PrecisionCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[0, 1, -1], #v[-1, 0, 1], #v[1, -1, 0]],
   1,
   2,
   2/3,
   false⟩
theorem bad_precision_beats_bound_verdict : bad_precision_beats_bound.faults = [.varianceMismatch] := by decide +kernel

def bad_response_negative : ResponseCert 4 :=
  ⟨#v[#v[-1, 2, 1, 0], #v[1, 0, 0, 1], #v[1, 0, 0, 4], #v[0, 1, 2, 0]],
   #v[1/6, 1/3, 1/6, 1/3],
   #v[0, 0, 0, 1],
   #v[true, true, true, false],
   #v[#v[1, 0, 0, 0], #v[0, 1, 0, 1/3], #v[0, 0, 1, 2/3], #v[0, 0, 0, 0]],
   #v[#v[1/2, -1/3, -1/6, 0], #v[-1/3, 5/9, -2/9, 0], #v[-1/6, -2/9, 7/18, 0], #v[0, 0, 0, 0]],
   true⟩
theorem bad_response_negative_verdict : bad_response_negative.faults = [.rateNegative] := by decide +kernel

def bad_response_one_way : ResponseCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 1],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[1/3, 0, -1/3], #v[-1/3, 1/3, 0], #v[0, -1/3, 1/3]],
   false⟩
theorem bad_response_one_way_verdict : bad_response_one_way.faults = [.jumpNotUndoable] := by decide +kernel

def bad_response_empty : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[0, 0, 0],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
   true⟩
theorem bad_response_empty_verdict : bad_response_empty.faults = [.weightNotPositive] := by decide +kernel

def bad_response_moving : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/2, 1/4, 1/4],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[3/2, -1/4, -1/2], #v[-1, 3/4, -1/4], #v[-1/2, -1/2, 3/4]],
   false⟩
theorem bad_response_moving_verdict : bad_response_moving.faults = [.notSteady] := by decide +kernel

def bad_response_parent : ResponseCert 4 :=
  ⟨#v[#v[0, 2, 1, 0], #v[1, 0, 0, 1], #v[1, 0, 0, 4], #v[0, 1, 2, 0]],
   #v[1/6, 1/3, 1/6, 1/3],
   #v[0, 0, 0, 0],
   #v[true, true, true, false],
   #v[#v[1, 0, 0, 0], #v[0, 1, 0, 1/3], #v[0, 0, 1, 2/3], #v[0, 0, 0, 0]],
   #v[#v[1/2, -1/3, -1/6, 0], #v[-1/3, 5/9, -2/9, 0], #v[-1/6, -2/9, 7/18, 0], #v[0, 0, 0, 0]],
   true⟩
theorem bad_response_parent_verdict : bad_response_parent.faults = [.notConnected] := by decide +kernel

def bad_response_no_terminal : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   #v[0, 0, 0],
   #v[false, false, false],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[5/6, -1/3, -1/2], #v[-1/3, 4/3, -1], #v[-1/2, -1, 3/2]],
   true⟩
theorem bad_response_no_terminal_verdict : bad_response_no_terminal.faults = [.terminalMissing] := by decide +kernel

def bad_response_shifted : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[2, 1, 1], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[5/6, -1/3, -1/2], #v[-1/3, 4/3, -1], #v[-1/2, -1, 3/2]],
   true⟩
theorem bad_response_shifted_verdict : bad_response_shifted.faults = [.answerNotFixed] := by decide +kernel

def bad_response_leak : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, false],
   #v[#v[1, 0, 1/2], #v[0, 1, 2/3], #v[0, 0, 0]],
   #v[#v[2/3, -7/9, 0], #v[-5/6, 7/9, 0], #v[0, 0, 0]],
   false⟩
theorem bad_response_leak_verdict : bad_response_leak.faults = [.answerLeaks] := by decide +kernel

def bad_response_leak_kept : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, false],
   #v[#v[1, 0, 1/2], #v[0, 1, 2/3], #v[0, 0, 0]],
   #v[#v[7/9, -7/9, 0], #v[-7/9, 7/9, 0], #v[0, 0, 0]],
   true⟩
theorem bad_response_leak_kept_verdict : bad_response_leak_kept.faults = [.answerLeaks, .matrixMismatch] := by decide +kernel

def bad_response_matrix : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, false],
   #v[#v[1, 0, 1/3], #v[0, 1, 2/3], #v[0, 0, 0]],
   #v[#v[1, -7/9, 0], #v[-7/9, 7/9, 0], #v[0, 0, 0]],
   true⟩
theorem bad_response_matrix_verdict : bad_response_matrix.faults = [.matrixMismatch] := by decide +kernel

def bad_response_verdict : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[1, -1/3, -2/3], #v[-2/3, 1, -1/3], #v[-1/3, -2/3, 1]],
   true⟩
theorem bad_response_verdict_verdict : bad_response_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_response_symmetrized : ResponseCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[0, 0, 0],
   #v[true, true, true],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[#v[1, -1/2, -1/2], #v[-1/2, 1, -1/2], #v[-1/2, -1/2, 1]],
   true⟩
theorem bad_response_symmetrized_verdict : bad_response_symmetrized.faults = [.matrixMismatch] := by decide +kernel

end EqTransport.Suite
