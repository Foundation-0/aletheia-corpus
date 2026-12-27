import EqTransport.Checker
/- Written by python/test_eq_transport.py. The kernel recomputes every verdict. -/
namespace EqTransport.Suite

/-! ### Genuine certificates -/

def proximal_strong : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   1,
   [(1, #v[1, 1])],
   1/2,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 1]⟩
theorem proximal_strong_verdict : proximal_strong.faults = [] := by decide +kernel
theorem proximal_strong_claim : proximal_strong.Claim := proximal_strong.sound proximal_strong_verdict

def proximal_flat : ProximalCert 2 :=
  ⟨#v[#v[1, -1], #v[-1, 1]],
   #v[0, 0],
   0,
   [(1, #v[1, -1])],
   3,
   #v[5, 1],
   [#v[23/7, 19/7], #v[149/49, 145/49], #v[1031/343, 1027/343]],
   #v[3, 3]⟩
theorem proximal_flat_verdict : proximal_flat.faults = [] := by decide +kernel
theorem proximal_flat_claim : proximal_flat.Claim := proximal_flat.sound proximal_flat_verdict

def proximal_resting : ProximalCert 1 :=
  ⟨#v[#v[3]],
   #v[6],
   3,
   [],
   100,
   #v[2],
   [#v[2], #v[2]],
   #v[2]⟩
theorem proximal_resting_verdict : proximal_resting.faults = [] := by decide +kernel
theorem proximal_resting_claim : proximal_resting.Claim := proximal_resting.sound proximal_resting_verdict

def proximal_long : ProximalCert 3 :=
  ⟨#v[#v[2, -1, 0], #v[-1, 2, -1], #v[0, -1, 2]],
   #v[1, 0, 1],
   0,
   [(1, #v[1, 0, 0]), (1, #v[1, -1, 0]), (1, #v[0, 1, -1]), (1, #v[0, 0, 1])],
   10,
   #v[0, 5, -3],
   [#v[1720/1687, 275/241, 1479/1687], #v[8578340/8537907, 58545/58081, 8520259/8537907], #v[43236693860/43210347327, 14008815/13997521, 43222696339/43210347327]],
   #v[1, 1, 1]⟩
theorem proximal_long_verdict : proximal_long.faults = [] := by decide +kernel
theorem proximal_long_claim : proximal_long.Claim := proximal_long.sound proximal_long_verdict

def explicit_below : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   3/5,
   .settles⟩
theorem explicit_below_verdict : explicit_below.faults = [] := by decide +kernel
theorem explicit_below_claim : explicit_below.Claim := explicit_below.sound explicit_below_verdict

def explicit_wall : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   2/3,
   .alternates⟩
theorem explicit_wall_verdict : explicit_wall.faults = [] := by decide +kernel
theorem explicit_wall_claim : explicit_wall.Claim := explicit_wall.sound explicit_wall_verdict

def explicit_beyond : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   7/10,
   .diverges⟩
theorem explicit_beyond_verdict : explicit_beyond.faults = [] := by decide +kernel
theorem explicit_beyond_claim : explicit_beyond.Claim := explicit_beyond.sound explicit_beyond_verdict

def explicit_graph : ExplicitCert 3 :=
  ⟨#v[#v[1, -1, 0], #v[-1, 2, -1], #v[0, -1, 1]],
   #v[1, -2, 1],
   3,
   2/3,
   .alternates⟩
theorem explicit_graph_verdict : explicit_graph.faults = [] := by decide +kernel
theorem explicit_graph_claim : explicit_graph.Claim := explicit_graph.sound explicit_graph_verdict

def work_turn : WorkCert 2 :=
  ⟨(#v[1, 0], #v[0, 1]),
   [(#v[0, 1], #v[-1, 0]), (#v[-1, 0], #v[0, -1]), (#v[0, -1], #v[1, 0])],
   4⟩
theorem work_turn_verdict : work_turn.faults = [] := by decide +kernel
theorem work_turn_claim : work_turn.Claim := work_turn.sound work_turn_verdict

def work_skew : WorkCert 2 :=
  ⟨(#v[0, 0], #v[0, 0]),
   [(#v[0, 1], #v[2, 0]), (#v[1, 1], #v[3, 0]), (#v[1, 0], #v[1, 0])],
   1⟩
theorem work_skew_verdict : work_skew.faults = [] := by decide +kernel
theorem work_skew_claim : work_skew.Claim := work_skew.sound work_skew_verdict

def gradient_chord : GradientCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)],
   #v[#v[0, 2, 3, -1], #v[-2, 0, 1, 0], #v[-3, -1, 0, -4], #v[1, 0, 4, 0]],
   #v[0, 2, 3, -1]⟩
theorem gradient_chord_verdict : gradient_chord.faults = [] := by decide +kernel
theorem gradient_chord_claim : gradient_chord.Claim := gradient_chord.sound gradient_chord_verdict

def gradient_tree : GradientCert 4 :=
  ⟨[(0, 1), (1, 2), (1, 3)],
   #v[#v[0, 5, 0, 0], #v[-5, 0, -2, 1/2], #v[0, 2, 0, 0], #v[0, -1/2, 0, 0]],
   #v[0, 5, 3, 11/2]⟩
theorem gradient_tree_verdict : gradient_tree.faults = [] := by decide +kernel
theorem gradient_tree_claim : gradient_tree.Claim := gradient_tree.sound gradient_tree_verdict

def curl_ring : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 1, 0, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   [1, 2, 3],
   4⟩
theorem curl_ring_verdict : curl_ring.faults = [] := by decide +kernel
theorem curl_ring_claim : curl_ring.Claim := curl_ring.sound curl_ring_verdict

def curl_chord : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)],
   #v[#v[0, 2, 3, -1], #v[-2, 0, 1, 0], #v[-3, -1, 0, -7/2], #v[1, 0, 7/2, 0]],
   0,
   [2, 3],
   1/2⟩
theorem curl_chord_verdict : curl_chord.faults = [] := by decide +kernel
theorem curl_chord_claim : curl_chord.Claim := curl_chord.sound curl_chord_verdict

def hodge_ring : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 3, 0, -1], #v[-3, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 3/2, 1, 1/2],
   #v[#v[0, 3/2, 0, -3/2], #v[-3/2, 0, 3/2, 0], #v[0, -3/2, 0, 3/2], #v[3/2, 0, -3/2, 0]],
   6,
   18⟩
theorem hodge_ring_verdict : hodge_ring.faults = [] := by decide +kernel
theorem hodge_ring_claim : hodge_ring.Claim := hodge_ring.sound hodge_ring_verdict

def hodge_chord : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)],
   #v[#v[0, 1, 1/2, 0], #v[-1, 0, 2, 0], #v[-1/2, -2, 0, 1], #v[0, 0, -1, 0]],
   #v[0, -1/8, 3/4, 7/8],
   #v[#v[0, 9/8, -1/4, -7/8], #v[-9/8, 0, 9/8, 0], #v[1/4, -9/8, 0, 7/8], #v[7/8, 0, -7/8, 0]],
   17/4,
   33/4⟩
theorem hodge_chord_verdict : hodge_chord.faults = [] := by decide +kernel
theorem hodge_chord_claim : hodge_chord.Claim := hodge_chord.sound hodge_chord_verdict

def hodge_pure : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 1, 0, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 0, 0, 0],
   #v[#v[0, 1, 0, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   8⟩
theorem hodge_pure_verdict : hodge_pure.faults = [] := by decide +kernel
theorem hodge_pure_claim : hodge_pure.Claim := hodge_pure.sound hodge_pure_verdict

/-! ### Tampered certificates -/

def bad_proximal_one_sided : ProximalCert 2 :=
  ⟨#v[#v[2, 0], #v[1, 2]],
   #v[2, 3],
   1,
   [(1, #v[1, 1])],
   1/2,
   #v[4, -2],
   [],
   #v[1, 1]⟩
theorem bad_proximal_one_sided_verdict : bad_proximal_one_sided.faults = [.matrixAsymmetric, .squaresMismatch] := by decide +kernel

def bad_proximal_concave : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   -1,
   [(1, #v[1, 1]), (2, #v[1, 0]), (2, #v[0, 1])],
   1/2,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 1]⟩
theorem bad_proximal_concave_verdict : bad_proximal_concave.faults = [.modulusNegative] := by decide +kernel

def bad_proximal_square : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   3,
   [(-1, #v[1, -1])],
   1/2,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 1]⟩
theorem bad_proximal_square_verdict : bad_proximal_square.faults = [.squareNegative] := by decide +kernel

def bad_proximal_modulus : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   2,
   [(1, #v[1, 1])],
   1/2,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 1]⟩
theorem bad_proximal_modulus_verdict : bad_proximal_modulus.faults = [.squaresMismatch] := by decide +kernel

def bad_proximal_no_step : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   1,
   [(1, #v[1, 1])],
   0,
   #v[4, -2],
   [],
   #v[1, 1]⟩
theorem bad_proximal_no_step_verdict : bad_proximal_no_step.faults = [.stepNotPositive] := by decide +kernel

def bad_proximal_no_step_path : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   1,
   [(1, #v[1, 1])],
   0,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 1]⟩
theorem bad_proximal_no_step_path_verdict : bad_proximal_no_step_path.faults = [.stepNotPositive, .pathBroken] := by decide +kernel

def bad_proximal_explicit_step : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   1,
   [(1, #v[1, 1])],
   1/2,
   #v[4, -2],
   [#v[5/2, -1/2]],
   #v[1, 1]⟩
theorem bad_proximal_explicit_step_verdict : bad_proximal_explicit_step.faults = [.pathBroken] := by decide +kernel

def bad_proximal_rest : ProximalCert 2 :=
  ⟨#v[#v[2, 1], #v[1, 2]],
   #v[3, 3],
   1,
   [(1, #v[1, 1])],
   1/2,
   #v[4, -2],
   [#v[3, -1], #v[7/3, -1/3], #v[17/9, 1/9], #v[43/27, 11/27]],
   #v[1, 2]⟩
theorem bad_proximal_rest_verdict : bad_proximal_rest.faults = [.restMoves] := by decide +kernel

def bad_explicit_no_direction : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[0, 0],
   3,
   2/3,
   .alternates⟩
theorem bad_explicit_no_direction_verdict : bad_explicit_no_direction.faults = [.directionZero] := by decide +kernel

def bad_explicit_direction : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, 1],
   3,
   2/3,
   .alternates⟩
theorem bad_explicit_direction_verdict : bad_explicit_direction.faults = [.eigenFails] := by decide +kernel

def bad_explicit_flat : ExplicitCert 2 :=
  ⟨#v[#v[1, -1], #v[-1, 1]],
   #v[1, 1],
   0,
   2/3,
   .settles⟩
theorem bad_explicit_flat_verdict : bad_explicit_flat.faults = [.curvatureNotPositive] := by decide +kernel

def bad_explicit_no_step : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   0,
   .settles⟩
theorem bad_explicit_no_step_verdict : bad_explicit_no_step.faults = [.stepNotPositive] := by decide +kernel

def bad_explicit_wall_settles : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   2/3,
   .settles⟩
theorem bad_explicit_wall_settles_verdict : bad_explicit_wall_settles.faults = [.regimeMismatch] := by decide +kernel

def bad_explicit_beyond_settles : ExplicitCert 2 :=
  ⟨#v[#v[2, -1], #v[-1, 2]],
   #v[1, -1],
   3,
   7/10,
   .settles⟩
theorem bad_explicit_beyond_settles_verdict : bad_explicit_beyond_settles.faults = [.regimeMismatch] := by decide +kernel

def bad_work_amount : WorkCert 2 :=
  ⟨(#v[1, 0], #v[0, 1]),
   [(#v[0, 1], #v[-1, 0]), (#v[-1, 0], #v[0, -1]), (#v[0, -1], #v[1, 0])],
   3⟩
theorem bad_work_amount_verdict : bad_work_amount.faults = [.workMismatch] := by decide +kernel

def bad_work_of_slope : WorkCert 2 :=
  ⟨(#v[1, 0], #v[1, 0]),
   [(#v[0, 1], #v[0, 1]), (#v[-1, 0], #v[-1, 0]), (#v[0, -1], #v[0, -1])],
   -4⟩
theorem bad_work_of_slope_verdict : bad_work_of_slope.faults = [.workNotPositive] := by decide +kernel

def bad_gradient_one_sided : GradientCert 4 :=
  ⟨[(0, 1), (1, 2), (1, 3)],
   #v[#v[0, 5, 1, 0], #v[-5, 0, -2, 1/2], #v[0, 2, 0, 0], #v[0, -1/2, 0, 0]],
   #v[0, 5, 3, 11/2]⟩
theorem bad_gradient_one_sided_verdict : bad_gradient_one_sided.faults = [.notAntisymmetric] := by decide +kernel

def bad_gradient_potential : GradientCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)],
   #v[#v[0, 2, 3, -1], #v[-2, 0, 1, 0], #v[-3, -1, 0, -4], #v[1, 0, 4, 0]],
   #v[0, 2, 3, 0]⟩
theorem bad_gradient_potential_verdict : bad_gradient_potential.faults = [.differenceMismatch] := by decide +kernel

def bad_curl_one_sided : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 1, 1, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   [1, 2, 3],
   4⟩
theorem bad_curl_one_sided_verdict : bad_curl_one_sided.faults = [.notAntisymmetric] := by decide +kernel

def bad_curl_missing : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 1, 0, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   [2, 3],
   2⟩
theorem bad_curl_missing_verdict : bad_curl_missing.faults = [.stepMissing] := by decide +kernel

def bad_curl_amount : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 1, 0, -1], #v[-1, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   [1, 2, 3],
   3⟩
theorem bad_curl_amount_verdict : bad_curl_amount.faults = [.circulationMismatch] := by decide +kernel

def bad_curl_still_loop : CurlCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)],
   #v[#v[0, 2, 3, -1], #v[-2, 0, 1, 0], #v[-3, -1, 0, -7/2], #v[1, 0, 7/2, 0]],
   0,
   [1, 2],
   0⟩
theorem bad_curl_still_loop_verdict : bad_curl_still_loop.faults = [.circulationZero] := by decide +kernel

def bad_hodge_one_sided : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 4, 0, -2], #v[-3, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 3/2, 1, 1/2],
   #v[#v[0, 5/2, 0, -5/2], #v[-3/2, 0, 3/2, 0], #v[0, -3/2, 0, 3/2], #v[3/2, 0, -3/2, 0]],
   6,
   26⟩
theorem bad_hodge_one_sided_verdict : bad_hodge_one_sided.faults = [.notAntisymmetric] := by decide +kernel

def bad_hodge_outside : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 4, -1, -1], #v[-4, 0, 2, 0], #v[1, -2, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 3/2, 1, 1/2],
   #v[#v[0, 5/2, -1, -3/2], #v[-5/2, 0, 5/2, 0], #v[1, -5/2, 0, 3/2], #v[3/2, 0, -3/2, 0]],
   6,
   36⟩
theorem bad_hodge_outside_verdict : bad_hodge_outside.faults = [.flowOutsideGraph] := by decide +kernel

def bad_hodge_remainder : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 4, 0, -1], #v[-4, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 3/2, 1, 1/2],
   #v[#v[0, 3/2, 0, -3/2], #v[-3/2, 0, 3/2, 0], #v[0, -3/2, 0, 3/2], #v[3/2, 0, -3/2, 0]],
   6,
   18⟩
theorem bad_hodge_remainder_verdict : bad_hodge_remainder.faults = [.remainderMismatch] := by decide +kernel

def bad_hodge_no_potential : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 3, 0, -1], #v[-3, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 0, 0, 0],
   #v[#v[0, 3, 0, -1], #v[-3, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   0,
   24⟩
theorem bad_hodge_no_potential_verdict : bad_hodge_no_potential.faults = [.remainderLeaks] := by decide +kernel

def bad_hodge_parts : HodgeCert 4 :=
  ⟨[(0, 1), (1, 2), (2, 3), (0, 3)],
   #v[#v[0, 3, 0, -1], #v[-3, 0, 1, 0], #v[0, -1, 0, 1], #v[1, 0, -1, 0]],
   #v[0, 3/2, 1, 1/2],
   #v[#v[0, 3/2, 0, -3/2], #v[-3/2, 0, 3/2, 0], #v[0, -3/2, 0, 3/2], #v[3/2, 0, -3/2, 0]],
   5,
   18⟩
theorem bad_hodge_parts_verdict : bad_hodge_parts.faults = [.partsMismatch] := by decide +kernel

end EqTransport.Suite
