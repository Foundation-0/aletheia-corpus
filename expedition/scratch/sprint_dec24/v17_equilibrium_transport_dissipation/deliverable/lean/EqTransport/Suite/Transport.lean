import EqTransport.Checker
/- Written by python/test_eq_transport.py. The kernel recomputes every verdict. -/
namespace EqTransport.Suite

/-! ### Genuine certificates -/

def transport_mixed : TransportCert 3 3 :=
  ⟨#v[#v[4, 1, 3], #v[2, 0, 5], #v[3, 2, 2]],
   #v[1/2, 1/3, 1/6],
   #v[1/4, 1/4, 1/2],
   #v[#v[0, 1/6, 1/3], #v[1/4, 1/12, 0], #v[0, 0, 1/6]],
   #v[3, 2, 2],
   #v[0, -2, 0],
   2⟩
theorem transport_mixed_verdict : transport_mixed.faults = [] := by decide +kernel
theorem transport_mixed_claim : transport_mixed.Claim := transport_mixed.sound transport_mixed_verdict

def transport_wide : TransportCert 2 4 :=
  ⟨#v[#v[3, 1, 4, 1], #v[5, 9, 2, 6]],
   #v[3/5, 2/5],
   #v[1/10, 1/5, 3/10, 2/5],
   #v[#v[0, 1/5, 0, 2/5], #v[1/10, 0, 3/10, 0]],
   #v[1, 5],
   #v[0, 0, -3, 0],
   17/10⟩
theorem transport_wide_verdict : transport_wide.faults = [] := by decide +kernel
theorem transport_wide_claim : transport_wide.Claim := transport_wide.sound transport_wide_verdict

def transport_rotation : TransportCert 3 3 :=
  ⟨#v[#v[1, 0, 3], #v[3, 1, 0], #v[0, 3, 1]],
   #v[1, 1, 1],
   #v[1, 1, 1],
   #v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   #v[0, 0, 0],
   #v[0, 0, 0],
   0⟩
theorem transport_rotation_verdict : transport_rotation.faults = [] := by decide +kernel
theorem transport_rotation_claim : transport_rotation.Claim := transport_rotation.sound transport_rotation_verdict

def transport_empty_source : TransportCert 3 2 :=
  ⟨#v[#v[0, 2], #v[1, 0], #v[3, 3]],
   #v[1, 0, 1],
   #v[3/2, 1/2],
   #v[#v[1, 0], #v[0, 0], #v[1/2, 1/2]],
   #v[0, 0, 3],
   #v[0, 0],
   3⟩
theorem transport_empty_source_verdict : transport_empty_source.faults = [] := by decide +kernel
theorem transport_empty_source_claim : transport_empty_source.Claim := transport_empty_source.sound transport_empty_source_verdict

def transport_negative_cost : TransportCert 2 2 :=
  ⟨#v[#v[-1, 1/2], #v[-1/3, 0]],
   #v[2, 1],
   #v[1, 2],
   #v[#v[1, 1], #v[0, 1]],
   #v[1/2, 0],
   #v[-3/2, 0],
   -1/2⟩
theorem transport_negative_cost_verdict : transport_negative_cost.faults = [] := by decide +kernel
theorem transport_negative_cost_claim : transport_negative_cost.Claim := transport_negative_cost.sound transport_negative_cost_verdict

def transport_point : TransportCert 1 1 :=
  ⟨#v[#v[7]],
   #v[2/3],
   #v[2/3],
   #v[#v[2/3]],
   #v[7],
   #v[0],
   14/3⟩
theorem transport_point_verdict : transport_point.faults = [] := by decide +kernel
theorem transport_point_claim : transport_point.Claim := transport_point.sound transport_point_verdict

def reroute_greedy : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   1,
   8⟩
theorem reroute_greedy_verdict : reroute_greedy.faults = [] := by decide +kernel
theorem reroute_greedy_claim : reroute_greedy.Claim := reroute_greedy.sound reroute_greedy_verdict

def reroute_rotation : RerouteCert 3 3 :=
  ⟨#v[#v[1, 0, 3], #v[3, 1, 0], #v[0, 3, 1]],
   #v[1, 1, 1],
   #v[1, 1, 1],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   (0, 0),
   [(1, 1), (2, 2)],
   1,
   3⟩
theorem reroute_rotation_verdict : reroute_rotation.faults = [] := by decide +kernel
theorem reroute_rotation_claim : reroute_rotation.Claim := reroute_rotation.sound reroute_rotation_verdict

def reroute_partial : RerouteCert 2 3 :=
  ⟨#v[#v[2, 5, 1], #v[2, 3, 3]],
   #v[1/2, 1/2],
   #v[1/3, 5/12, 1/4],
   #v[#v[1/3, 1/6, 0], #v[0, 1/4, 1/4]],
   (0, 0),
   [(1, 2)],
   1/8,
   2⟩
theorem reroute_partial_verdict : reroute_partial.faults = [] := by decide +kernel
theorem reroute_partial_claim : reroute_partial.Claim := reroute_partial.sound reroute_partial_verdict

def distance_path : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem distance_path_verdict : distance_path.faults = [] := by decide +kernel
theorem distance_path_claim : distance_path.Claim := distance_path.sound distance_path_verdict

def distance_ring : DistanceCert 5 :=
  ⟨#v[#v[0, 1, 0, 0, 1], #v[1, 0, 2, 0, 0], #v[0, 2, 0, 1, 0], #v[0, 0, 1, 0, 3], #v[1, 0, 0, 3, 0]],
   #v[#v[0, 1, 3, 4, 1], #v[1, 0, 2, 3, 2], #v[3, 2, 0, 1, 4], #v[4, 3, 1, 0, 3], #v[1, 2, 4, 3, 0]],
   #v[#v[[], [], [1], [1, 2], []], #v[[], [], [], [2], [0]], #v[[1], [], [], [], [1, 0]], #v[[2, 1], [2], [], [], []], #v[[], [0], [0, 1], [], []]],
   #v[1, 0, 1, 0, 0],
   #v[0, 0, 0, 1, 1],
   #v[#v[0, 0, 0, 0, 1], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 1, 0], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]],
   #v[1, 0, 1, 0, 0],
   2⟩
theorem distance_ring_verdict : distance_ring.faults = [] := by decide +kernel
theorem distance_ring_claim : distance_ring.Claim := distance_ring.sound distance_ring_verdict

def distance_chord : DistanceCert 4 :=
  ⟨#v[#v[0, 1/2, 2, 1], #v[1/2, 0, 1/3, 0], #v[2, 1/3, 0, 1], #v[1, 0, 1, 0]],
   #v[#v[0, 1/2, 5/6, 1], #v[1/2, 0, 1/3, 4/3], #v[5/6, 1/3, 0, 1], #v[1, 4/3, 1, 0]],
   #v[#v[[], [], [1], []], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[], [2], [], []]],
   #v[3/4, 0, 1/4, 0],
   #v[0, 1/2, 0, 1/2],
   #v[#v[0, 1/4, 0, 1/2], #v[0, 0, 0, 0], #v[0, 1/4, 0, 0], #v[0, 0, 0, 0]],
   #v[1, 1/2, 5/6, 0],
   17/24⟩
theorem distance_chord_verdict : distance_chord.faults = [] := by decide +kernel
theorem distance_chord_claim : distance_chord.Claim := distance_chord.sound distance_chord_verdict

def split_forced : SplitCert 1 2 :=
  ⟨#v[#v[1, 1]],
   #v[1],
   #v[1/2, 1/2],
   #v[#v[1/2, 1/2]],
   0,
   1⟩
theorem split_forced_verdict : split_forced.faults = [] := by decide +kernel
theorem split_forced_claim : split_forced.Claim := split_forced.sound split_forced_verdict

def split_dearer : SplitCert 3 2 :=
  ⟨#v[#v[0, 10], #v[10, 0], #v[1, 1]],
   #v[1, 1, 2],
   #v[2, 2],
   #v[#v[1, 0], #v[0, 1], #v[1, 1]],
   2,
   10⟩
theorem split_dearer_verdict : split_dearer.faults = [] := by decide +kernel
theorem split_dearer_claim : split_dearer.Claim := split_dearer.sound split_dearer_verdict

def split_thirds : SplitCert 2 3 :=
  ⟨#v[#v[0, 1, 2], #v[2, 1, 0]],
   #v[1/2, 1/2],
   #v[1/3, 1/3, 1/3],
   #v[#v[1/3, 1/6, 0], #v[0, 1/6, 1/3]],
   0,
   1⟩
theorem split_thirds_verdict : split_thirds.faults = [] := by decide +kernel
theorem split_thirds_claim : split_thirds.Claim := split_thirds.sound split_thirds_verdict

/-! ### Tampered certificates -/

def bad_transport_debt : TransportCert 1 1 :=
  ⟨#v[#v[7]],
   #v[-2/3],
   #v[-2/3],
   #v[#v[-2/3]],
   #v[7],
   #v[0],
   -14/3⟩
theorem bad_transport_debt_verdict : bad_transport_debt.faults = [.planNegative] := by decide +kernel

def bad_transport_source : TransportCert 2 2 :=
  ⟨#v[#v[-1, 1/2], #v[-1/3, 0]],
   #v[3, 1],
   #v[1, 2],
   #v[#v[1, 1], #v[0, 1]],
   #v[1/2, 0],
   #v[-3/2, 0],
   -1/2⟩
theorem bad_transport_source_verdict : bad_transport_source.faults = [.rowMismatch] := by decide +kernel

def bad_transport_target : TransportCert 2 2 :=
  ⟨#v[#v[-1, 1/2], #v[-1/3, 0]],
   #v[2, 1],
   #v[1, 3],
   #v[#v[1, 1], #v[0, 1]],
   #v[1/2, 0],
   #v[-3/2, 0],
   -1/2⟩
theorem bad_transport_target_verdict : bad_transport_target.faults = [.columnMismatch] := by decide +kernel

def bad_transport_price : TransportCert 3 2 :=
  ⟨#v[#v[0, 2], #v[1, 0], #v[3, 3]],
   #v[1, 0, 1],
   #v[3/2, 1/2],
   #v[#v[1, 0], #v[0, 0], #v[1/2, 1/2]],
   #v[0, 1, 3],
   #v[0, 0],
   3⟩
theorem bad_transport_price_verdict : bad_transport_price.faults = [.priceTooHigh] := by decide +kernel

def bad_transport_slack : TransportCert 3 3 :=
  ⟨#v[#v[4, 1, 3], #v[2, 0, 5], #v[3, 2, 2]],
   #v[1/2, 1/3, 1/6],
   #v[1/4, 1/4, 1/2],
   #v[#v[0, 1/6, 1/3], #v[1/4, 1/12, 0], #v[0, 0, 1/6]],
   #v[2, 2, 2],
   #v[0, -2, 0],
   2⟩
theorem bad_transport_slack_verdict : bad_transport_slack.faults = [.pairNotTight] := by decide +kernel

def bad_transport_total : TransportCert 3 3 :=
  ⟨#v[#v[4, 1, 3], #v[2, 0, 5], #v[3, 2, 2]],
   #v[1/2, 1/3, 1/6],
   #v[1/4, 1/4, 1/2],
   #v[#v[0, 1/6, 1/3], #v[1/4, 1/12, 0], #v[0, 0, 1/6]],
   #v[3, 2, 2],
   #v[0, -2, 0],
   1⟩
theorem bad_transport_total_verdict : bad_transport_total.faults = [.totalMismatch] := by decide +kernel

def bad_transport_not_cheapest : TransportCert 3 3 :=
  ⟨#v[#v[1, 0, 3], #v[3, 1, 0], #v[0, 3, 1]],
   #v[1, 1, 1],
   #v[1, 1, 1],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   #v[0, 0, 0],
   #v[0, 0, 0],
   0⟩
theorem bad_transport_not_cheapest_verdict : bad_transport_not_cheapest.faults = [.pairNotTight, .totalMismatch] := by decide +kernel

def bad_reroute_debt : RerouteCert 2 3 :=
  ⟨#v[#v[2, 5, 1], #v[2, 3, 3]],
   #v[1/2, 1/2],
   #v[1/3, 5/12, 1/4],
   #v[#v[1/3, 7/24, -1/8], #v[0, 1/8, 3/8]],
   (0, 0),
   [(1, 2)],
   1/8,
   2⟩
theorem bad_reroute_debt_verdict : bad_reroute_debt.faults = [.planNegative] := by decide +kernel

def bad_reroute_source : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[2, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   1,
   8⟩
theorem bad_reroute_source_verdict : bad_reroute_source.faults = [.rowMismatch] := by decide +kernel

def bad_reroute_target : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 0],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   1,
   8⟩
theorem bad_reroute_target_verdict : bad_reroute_target.faults = [.columnMismatch] := by decide +kernel

def bad_reroute_unused : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(0, 1), (1, 1)],
   1,
   8⟩
theorem bad_reroute_unused_verdict : bad_reroute_unused.faults = [.pairUnused] := by decide +kernel

def bad_reroute_unused_start : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (1, 0),
   [(0, 1)],
   1,
   8⟩
theorem bad_reroute_unused_start_verdict : bad_reroute_unused_start.faults = [.pairUnused, .savingMismatch, .amountTooLarge] := by decide +kernel

def bad_reroute_saving : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   1,
   7⟩
theorem bad_reroute_saving_verdict : bad_reroute_saving.faults = [.savingMismatch] := by decide +kernel

def bad_reroute_swap : RerouteCert 3 3 :=
  ⟨#v[#v[1, 0, 3], #v[3, 1, 0], #v[0, 3, 1]],
   #v[1, 1, 1],
   #v[1, 1, 1],
   #v[#v[1, 0, 0], #v[0, 1, 0], #v[0, 0, 1]],
   (0, 0),
   [(1, 1)],
   1,
   -1⟩
theorem bad_reroute_swap_verdict : bad_reroute_swap.faults = [.savingNotPositive] := by decide +kernel

def bad_reroute_nothing : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   0,
   8⟩
theorem bad_reroute_nothing_verdict : bad_reroute_nothing.faults = [.amountNotPositive] := by decide +kernel

def bad_reroute_too_much : RerouteCert 2 2 :=
  ⟨#v[#v[0, 1], #v[1, 10]],
   #v[1, 1],
   #v[1, 1],
   #v[#v[1, 0], #v[0, 1]],
   (0, 0),
   [(1, 1)],
   2,
   8⟩
theorem bad_reroute_too_much_verdict : bad_reroute_too_much.faults = [.amountTooLarge] := by decide +kernel

def bad_distance_negative : DistanceCert 4 :=
  ⟨#v[#v[0, 1, -1, 0], #v[1, 0, 1, 0], #v[-1, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_negative_verdict : bad_distance_negative.faults = [.lengthNegative] := by decide +kernel

def bad_distance_one_way : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 5, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_one_way_verdict : bad_distance_one_way.faults = [.lengthAsymmetric] := by decide +kernel

def bad_distance_self : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[1, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_self_verdict : bad_distance_self.faults = [.selfDistance] := by decide +kernel

def bad_distance_detour : DistanceCert 4 :=
  ⟨#v[#v[0, 1/2, 2, 1], #v[1/2, 0, 1/3, 0], #v[2, 1/3, 0, 1], #v[1, 0, 1, 0]],
   #v[#v[0, 1/2, 2, 1], #v[1/2, 0, 1/3, 4/3], #v[5/6, 1/3, 0, 1], #v[1, 4/3, 1, 0]],
   #v[#v[[], [], [], []], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[], [2], [], []]],
   #v[3/4, 0, 1/4, 0],
   #v[0, 1/2, 0, 1/2],
   #v[#v[0, 1/4, 0, 1/2], #v[0, 0, 0, 0], #v[0, 1/4, 0, 0], #v[0, 0, 0, 0]],
   #v[1, 1/2, 5/6, 0],
   17/24⟩
theorem bad_distance_detour_verdict : bad_distance_detour.faults = [.shortcut] := by decide +kernel

def bad_distance_gap : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_gap_verdict : bad_distance_gap.faults = [.walkFails] := by decide +kernel

def bad_distance_too_short : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 2], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_too_short_verdict : bad_distance_too_short.faults = [.walkFails, .potentialSteep] := by decide +kernel

def bad_distance_debt : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, -1/4, 0],
   #v[0, 1/4, 0, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, -1/4, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_debt_verdict : bad_distance_debt.faults = [.planNegative] := by decide +kernel

def bad_distance_source : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_source_verdict : bad_distance_source.faults = [.rowMismatch] := by decide +kernel

def bad_distance_target : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[1, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   7/4⟩
theorem bad_distance_target_verdict : bad_distance_target.faults = [.columnMismatch] := by decide +kernel

def bad_distance_steep : DistanceCert 5 :=
  ⟨#v[#v[0, 1, 0, 0, 1], #v[1, 0, 2, 0, 0], #v[0, 2, 0, 1, 0], #v[0, 0, 1, 0, 3], #v[1, 0, 0, 3, 0]],
   #v[#v[0, 1, 3, 4, 1], #v[1, 0, 2, 3, 2], #v[3, 2, 0, 1, 4], #v[4, 3, 1, 0, 3], #v[1, 2, 4, 3, 0]],
   #v[#v[[], [], [1], [1, 2], []], #v[[], [], [], [2], [0]], #v[[1], [], [], [], [1, 0]], #v[[2, 1], [2], [], [], []], #v[[], [0], [0, 1], [], []]],
   #v[1, 0, 1, 0, 0],
   #v[0, 0, 0, 1, 1],
   #v[#v[0, 0, 0, 0, 1], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 1, 0], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]],
   #v[1, 5, 1, 0, 0],
   2⟩
theorem bad_distance_steep_verdict : bad_distance_steep.faults = [.potentialSteep] := by decide +kernel

def bad_distance_level : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[0, 0, 0, 0],
   7/4⟩
theorem bad_distance_level_verdict : bad_distance_level.faults = [.potentialLoose] := by decide +kernel

def bad_distance_total : DistanceCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[0, 0, 1, 0]],
   #v[#v[0, 1, 2, 3], #v[1, 0, 1, 2], #v[2, 1, 0, 1], #v[3, 2, 1, 0]],
   #v[#v[[], [], [1], [1, 2]], #v[[], [], [], [2]], #v[[1], [], [], []], #v[[2, 1], [2], [], []]],
   #v[1/2, 1/2, 0, 0],
   #v[0, 1/4, 1/4, 1/2],
   #v[#v[0, 1/4, 1/4, 0], #v[0, 0, 0, 1/2], #v[0, 0, 0, 0], #v[0, 0, 0, 0]],
   #v[3, 2, 1, 0],
   2⟩
theorem bad_distance_total_verdict : bad_distance_total.faults = [.totalMismatch] := by decide +kernel

def bad_split_debt : SplitCert 1 2 :=
  ⟨#v[#v[1, 1]],
   #v[1],
   #v[-1/2, 3/2],
   #v[#v[-1/2, 3/2]],
   0,
   1⟩
theorem bad_split_debt_verdict : bad_split_debt.faults = [.planNegative] := by decide +kernel

def bad_split_source : SplitCert 1 2 :=
  ⟨#v[#v[1, 1]],
   #v[2],
   #v[1/2, 1/2],
   #v[#v[1/2, 1/2]],
   0,
   1⟩
theorem bad_split_source_verdict : bad_split_source.faults = [.rowMismatch] := by decide +kernel

def bad_split_target : SplitCert 1 2 :=
  ⟨#v[#v[1, 1]],
   #v[1],
   #v[1/2, 1/3],
   #v[#v[1/2, 1/2]],
   0,
   1⟩
theorem bad_split_target_verdict : bad_split_target.faults = [.columnMismatch] := by decide +kernel

def bad_split_count : SplitCert 3 2 :=
  ⟨#v[#v[0, 10], #v[10, 0], #v[1, 1]],
   #v[1, 1, 2],
   #v[2, 2],
   #v[#v[1, 0], #v[0, 1], #v[1, 1]],
   3,
   10⟩
theorem bad_split_count_verdict : bad_split_count.faults = [.mapCountMismatch] := by decide +kernel

def bad_split_margin : SplitCert 3 2 :=
  ⟨#v[#v[0, 10], #v[10, 0], #v[1, 1]],
   #v[1, 1, 2],
   #v[2, 2],
   #v[#v[1, 0], #v[0, 1], #v[1, 1]],
   2,
   0⟩
theorem bad_split_margin_verdict : bad_split_margin.faults = [.marginNotPositive] := by decide +kernel

def bad_split_cheap_map : SplitCert 3 2 :=
  ⟨#v[#v[0, 10], #v[10, 0], #v[1, 1]],
   #v[1, 1, 2],
   #v[2, 2],
   #v[#v[1, 0], #v[0, 1], #v[1, 1]],
   2,
   11⟩
theorem bad_split_cheap_map_verdict : bad_split_cheap_map.faults = [.mapTooCheap] := by decide +kernel

end EqTransport.Suite
