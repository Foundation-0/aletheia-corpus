import EqTransport.Checker
/- Written by python/test_eq_transport.py. The kernel recomputes every verdict. -/
namespace EqTransport.Suite

/-! ### Genuine certificates -/

def balance_ring : BalanceCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2]⟩
theorem balance_ring_verdict : balance_ring.faults = [] := by decide +kernel
theorem balance_ring_claim : balance_ring.Claim := balance_ring.sound balance_ring_verdict

def balance_square : BalanceCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 3, 0], #v[0, 1, 0, 1/6], #v[1, 0, 1, 0]],
   #v[1, 2, 6, 1]⟩
theorem balance_square_verdict : balance_square.faults = [] := by decide +kernel
theorem balance_square_claim : balance_square.Claim := balance_square.sound balance_square_verdict

def balance_single : BalanceCert 1 :=
  ⟨#v[#v[5]],
   #v[1]⟩
theorem balance_single_verdict : balance_single.faults = [] := by decide +kernel
theorem balance_single_claim : balance_single.Claim := balance_single.sound balance_single_verdict

def affinity_ring : AffinityCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   0,
   [1, 2],
   8,
   1⟩
theorem affinity_ring_verdict : affinity_ring.faults = [] := by decide +kernel
theorem affinity_ring_claim : affinity_ring.Claim := affinity_ring.sound affinity_ring_verdict

def affinity_square : AffinityCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   0,
   [1, 2, 3],
   2,
   1⟩
theorem affinity_square_verdict : affinity_square.faults = [] := by decide +kernel
theorem affinity_square_claim : affinity_square.Claim := affinity_square.sound affinity_square_verdict

def affinity_slight : AffinityCert 3 :=
  ⟨#v[#v[0, 1, 1], #v[1, 0, 1], #v[1001/1000, 1, 0]],
   0,
   [1, 2],
   1001/1000,
   1⟩
theorem affinity_slight_verdict : affinity_slight.faults = [] := by decide +kernel
theorem affinity_slight_claim : affinity_slight.Claim := affinity_slight.sound affinity_slight_verdict

def affinity_figure_eight : AffinityCert 4 :=
  ⟨#v[#v[0, 3, 1, 0], #v[1, 0, 2, 1], #v[2, 1, 0, 1], #v[0, 1, 2, 0]],
   0,
   [1, 3, 2, 1, 2],
   24,
   2⟩
theorem affinity_figure_eight_verdict : affinity_figure_eight.faults = [] := by decide +kernel
theorem affinity_figure_eight_claim : affinity_figure_eight.Claim := affinity_figure_eight.sound affinity_figure_eight_verdict

def steady_ring : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   2/3,
   false⟩
theorem steady_ring_verdict : steady_ring.faults = [] := by decide +kernel
theorem steady_ring_claim : steady_ring.Claim := steady_ring.sound steady_ring_verdict

def steady_square : SteadyCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   #v[2/11, 7/22, 3/11, 5/22],
   2224/70785,
   false⟩
theorem steady_square_verdict : steady_square.faults = [] := by decide +kernel
theorem steady_square_claim : steady_square.Claim := steady_square.sound steady_square_verdict

def steady_loops : SteadyCert 4 :=
  ⟨#v[#v[0, 3, 1, 0], #v[1, 0, 2, 1], #v[2, 1, 0, 1], #v[0, 1, 2, 0]],
   #v[13/59, 17/59, 35/118, 23/118],
   114605513/130935042,
   false⟩
theorem steady_loops_verdict : steady_loops.faults = [] := by decide +kernel
theorem steady_loops_claim : steady_loops.Claim := steady_loops.sound steady_loops_verdict

def steady_even : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   0,
   true⟩
theorem steady_even_verdict : steady_even.faults = [] := by decide +kernel
theorem steady_even_claim : steady_even.Claim := steady_even.sound steady_even_verdict

def entropy_ring : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], []], #v[[], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   173/250,
   719/1000⟩
theorem entropy_ring_verdict : entropy_ring.faults = [] := by decide +kernel
theorem entropy_ring_claim : entropy_ring.Claim := entropy_ring.sound entropy_ring_verdict

def entropy_square : EntropyCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   #v[2/11, 7/22, 3/11, 5/22],
   #v[#v[[], [43/42, 44/43, 45/44, 46/45, 47/46, 48/47], [], []], #v[[], [], [37/36, 38/37, 39/38, 40/39, 41/40, 42/41], []], #v[[], [], [], [31/30, 32/31, 33/32, 34/33, 35/34, 36/35]], #v[[25/24, 26/25, 27/26, 28/27, 29/28, 30/29], [], [], []]],
   31/1000,
   4/125⟩
theorem entropy_square_verdict : entropy_square.faults = [] := by decide +kernel
theorem entropy_square_claim : entropy_square.Claim := entropy_square.sound entropy_square_verdict

def entropy_even : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/6, 1/3, 1/2],
   #v[#v[[], [], []], #v[[], [], []], #v[[], [], []]],
   0,
   0⟩
theorem entropy_even_verdict : entropy_even.faults = [] := by decide +kernel
theorem entropy_even_claim : entropy_even.Claim := entropy_even.sound entropy_even_verdict

def circulation_rings : CirculationCert 5 :=
  ⟨#v[#v[0, 3, -2, -1, 0], #v[-3, 0, 3, 0, 0], #v[2, -3, 0, 1, 0], #v[1, 0, -1, 0, 0], #v[0, 0, 0, 0, 0]],
   [(2, 0, [1, 2]), (1, 0, [1, 2, 3])]⟩
theorem circulation_rings_verdict : circulation_rings.faults = [] := by decide +kernel
theorem circulation_rings_claim : circulation_rings.Claim := circulation_rings.sound circulation_rings_verdict

def circulation_ring : CirculationCert 3 :=
  ⟨#v[#v[0, 1/3, -1/3], #v[-1/3, 0, 1/3], #v[1/3, -1/3, 0]],
   [(1/3, 0, [1, 2])]⟩
theorem circulation_ring_verdict : circulation_ring.faults = [] := by decide +kernel
theorem circulation_ring_claim : circulation_ring.Claim := circulation_ring.sound circulation_ring_verdict

def circulation_loops : CirculationCert 4 :=
  ⟨#v[#v[0, 22/59, -22/59, 0], #v[-22/59, 0, 33/118, 11/118], #v[22/59, -33/118, 0, -11/118], #v[0, -11/118, 11/118, 0]],
   [(33/118, 0, [1, 2]), (11/118, 0, [1, 3, 2])]⟩
theorem circulation_loops_verdict : circulation_loops.faults = [] := by decide +kernel
theorem circulation_loops_claim : circulation_loops.Claim := circulation_loops.sound circulation_loops_verdict

def circulation_still : CirculationCert 3 :=
  ⟨#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
   []⟩
theorem circulation_still_verdict : circulation_still.faults = [] := by decide +kernel
theorem circulation_still_claim : circulation_still.Claim := circulation_still.sound circulation_still_verdict

def forest_path : ForestCert 3 :=
  ⟨#v[#v[0, 2, 0], #v[5, 0, 1], #v[0, 7, 0]],
   #v[0, 0, 1]⟩
theorem forest_path_verdict : forest_path.faults = [] := by decide +kernel
theorem forest_path_claim : forest_path.Claim := forest_path.sound forest_path_verdict

def forest_star : ForestCert 4 :=
  ⟨#v[#v[0, 1, 2, 3], #v[4, 0, 0, 0], #v[5, 0, 0, 0], #v[6, 0, 0, 0]],
   #v[0, 0, 0, 0]⟩
theorem forest_star_verdict : forest_star.faults = [] := by decide +kernel
theorem forest_star_claim : forest_star.Claim := forest_star.sound forest_star_verdict

def forest_parts : ForestCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[3, 0, 0, 0], #v[0, 0, 0, 1/2], #v[0, 0, 2, 0]],
   #v[0, 0, 0, 2]⟩
theorem forest_parts_verdict : forest_parts.faults = [] := by decide +kernel
theorem forest_parts_claim : forest_parts.Claim := forest_parts.sound forest_parts_verdict

/-! ### Tampered certificates -/

def bad_balance_negative : BalanceCert 4 :=
  ⟨#v[#v[0, 2, -6, 1], #v[1, 0, 3, 0], #v[-1, 1, 0, 1/6], #v[1, 0, 1, 0]],
   #v[1, 2, 6, 1]⟩
theorem bad_balance_negative_verdict : bad_balance_negative.faults = [.rateNegative] := by decide +kernel

def bad_balance_one_way : BalanceCert 4 :=
  ⟨#v[#v[0, 2, 1, 1], #v[1, 0, 3, 0], #v[0, 1, 0, 1/6], #v[1, 0, 1, 0]],
   #v[1, 2, 6, 1]⟩
theorem bad_balance_one_way_verdict : bad_balance_one_way.faults = [.jumpNotUndoable, .notBalanced] := by decide +kernel

def bad_balance_empty : BalanceCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[0, 0, 0]⟩
theorem bad_balance_empty_verdict : bad_balance_empty.faults = [.weightNotPositive] := by decide +kernel

def bad_balance_uniform : BalanceCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/3, 1/3, 1/3]⟩
theorem bad_balance_uniform_verdict : bad_balance_uniform.faults = [.notBalanced] := by decide +kernel

def bad_affinity_negative : AffinityCert 4 :=
  ⟨#v[#v[0, 2, -1, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   0,
   [1, 2, 3],
   2,
   1⟩
theorem bad_affinity_negative_verdict : bad_affinity_negative.faults = [.rateNegative] := by decide +kernel

def bad_affinity_one_way : AffinityCert 4 :=
  ⟨#v[#v[0, 2, 1, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   0,
   [1, 2, 3],
   2,
   1⟩
theorem bad_affinity_one_way_verdict : bad_affinity_one_way.faults = [.jumpNotUndoable] := by decide +kernel

def bad_affinity_missing : AffinityCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   0,
   [2, 3],
   2,
   1⟩
theorem bad_affinity_missing_verdict : bad_affinity_missing.faults = [.stepMissing, .productMismatch] := by decide +kernel

def bad_affinity_missing_equal : AffinityCert 4 :=
  ⟨#v[#v[0, 2, 0, 1], #v[1, 0, 1, 0], #v[0, 1, 0, 1], #v[1, 0, 1, 0]],
   0,
   [2, 3],
   0,
   0⟩
theorem bad_affinity_missing_equal_verdict : bad_affinity_missing_equal.faults = [.stepMissing, .productsEqual] := by decide +kernel

def bad_affinity_product : AffinityCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   0,
   [1, 2],
   9,
   1⟩
theorem bad_affinity_product_verdict : bad_affinity_product.faults = [.productMismatch] := by decide +kernel

def bad_affinity_there_and_back : AffinityCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   0,
   [1],
   2,
   2⟩
theorem bad_affinity_there_and_back_verdict : bad_affinity_there_and_back.faults = [.productsEqual] := by decide +kernel

def bad_steady_negative : SteadyCert 4 :=
  ⟨#v[#v[0, 2, -3, 1], #v[1, 0, 1, 0], #v[-2, 1, 0, 1], #v[1, 0, 1, 0]],
   #v[2/11, 7/22, 3/11, 5/22],
   2224/70785,
   false⟩
theorem bad_steady_negative_verdict : bad_steady_negative.faults = [.rateNegative] := by decide +kernel

def bad_steady_one_way : SteadyCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   #v[1/3, 1/3, 1/3],
   2,
   false⟩
theorem bad_steady_one_way_verdict : bad_steady_one_way.faults = [.jumpNotUndoable] := by decide +kernel

def bad_steady_empty : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[0, 0, 0],
   0,
   true⟩
theorem bad_steady_empty_verdict : bad_steady_empty.faults = [.weightNotPositive] := by decide +kernel

def bad_steady_moving : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/3, 1/3, 1/3],
   46/45,
   false⟩
theorem bad_steady_moving_verdict : bad_steady_moving.faults = [.notSteady] := by decide +kernel

def bad_steady_loss : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   3/4,
   false⟩
theorem bad_steady_loss_verdict : bad_steady_loss.faults = [.lossMismatch] := by decide +kernel

def bad_steady_free_current : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   0,
   true⟩
theorem bad_steady_free_current_verdict : bad_steady_free_current.faults = [.lossMismatch] := by decide +kernel

def bad_steady_verdict : SteadyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   2/3,
   true⟩
theorem bad_steady_verdict_verdict : bad_steady_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_entropy_negative : EntropyCert 4 :=
  ⟨#v[#v[0, 2, -3, 1], #v[1, 0, 1, 0], #v[-2, 1, 0, 1], #v[1, 0, 1, 0]],
   #v[2/11, 7/22, 3/11, 5/22],
   #v[#v[[], [43/42, 44/43, 45/44, 46/45, 47/46, 48/47], [], []], #v[[], [], [37/36, 38/37, 39/38, 40/39, 41/40, 42/41], []], #v[[], [], [], [31/30, 32/31, 33/32, 34/33, 35/34, 36/35]], #v[[25/24, 26/25, 27/26, 28/27, 29/28, 30/29], [], [], []]],
   31/1000,
   4/125⟩
theorem bad_entropy_negative_verdict : bad_entropy_negative.faults = [.rateNegative] := by decide +kernel

def bad_entropy_one_way : EntropyCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], []], #v[[], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   173/250,
   719/1000⟩
theorem bad_entropy_one_way_verdict : bad_entropy_one_way.faults = [.jumpNotUndoable, .factorProductWrong] := by decide +kernel

def bad_entropy_empty : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[0, 0, 0],
   #v[#v[[], [], []], #v[[], [], []], #v[[], [], []]],
   0,
   0⟩
theorem bad_entropy_empty_verdict : bad_entropy_empty.faults = [.weightNotPositive] := by decide +kernel

def bad_entropy_moving : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 3], #v[1, 0, 3], #v[1, 2, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [2], [3]], #v[[], [], [3/2]], #v[[], [], []]],
   1,
   2⟩
theorem bad_entropy_moving_verdict : bad_entropy_moving.faults = [.notSteady] := by decide +kernel

def bad_entropy_small_factor : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], []], #v[[1/2], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   173/250,
   719/1000⟩
theorem bad_entropy_small_factor_verdict : bad_entropy_small_factor.faults = [.factorBelowOne] := by decide +kernel

def bad_entropy_factors : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10], []], #v[[], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   0,
   719/1000⟩
theorem bad_entropy_factors_verdict : bad_entropy_factors.faults = [.factorProductWrong] := by decide +kernel

def bad_entropy_lower : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], []], #v[[], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   7/10,
   719/1000⟩
theorem bad_entropy_lower_verdict : bad_entropy_lower.faults = [.lowerTooHigh] := by decide +kernel

def bad_entropy_upper : EntropyCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[1, 0, 2], #v[2, 1, 0]],
   #v[1/3, 1/3, 1/3],
   #v[#v[[], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], []], #v[[], [], [11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19]], #v[[11/10, 12/11, 13/12, 14/13, 15/14, 16/15, 17/16, 18/17, 19/18, 20/19], [], []]],
   173/250,
   7/10⟩
theorem bad_entropy_upper_verdict : bad_entropy_upper.faults = [.upperTooLow] := by decide +kernel

def bad_circulation_one_sided : CirculationCert 5 :=
  ⟨#v[#v[0, 3, -2, -1, 1], #v[-3, 0, 3, 0, 0], #v[2, -3, 0, 1, 0], #v[1, 0, -1, 0, 0], #v[0, 0, 0, 0, 0]],
   [(2, 0, [1, 2]), (1, 0, [1, 2, 3])]⟩
theorem bad_circulation_one_sided_verdict : bad_circulation_one_sided.faults = [.notAntisymmetric, .sumMismatch] := by decide +kernel

def bad_circulation_empty_cycle : CirculationCert 5 :=
  ⟨#v[#v[0, 3, -2, -1, 0], #v[-3, 0, 3, 0, 0], #v[2, -3, 0, 1, 0], #v[1, 0, -1, 0, 0], #v[0, 0, 0, 0, 0]],
   [(2, 0, [1, 2]), (1, 0, [1, 2, 3]), (0, 0, [1, 2])]⟩
theorem bad_circulation_empty_cycle_verdict : bad_circulation_empty_cycle.faults = [.cycleNotPositive] := by decide +kernel

def bad_circulation_twice : CirculationCert 5 :=
  ⟨#v[#v[0, 3, -2, -1, 0], #v[-3, 0, 3, 0, 0], #v[2, -3, 0, 1, 0], #v[1, 0, -1, 0, 0], #v[0, 0, 0, 0, 0]],
   [(1, 0, [1, 2, 0, 1, 2, 3]), (1, 0, [1, 2])]⟩
theorem bad_circulation_twice_verdict : bad_circulation_twice.faults = [.cycleBroken] := by decide +kernel

def bad_circulation_amount : CirculationCert 5 :=
  ⟨#v[#v[0, 3, -2, -1, 0], #v[-3, 0, 3, 0, 0], #v[2, -3, 0, 1, 0], #v[1, 0, -1, 0, 0], #v[0, 0, 0, 0, 0]],
   [(3, 0, [1, 2]), (1, 0, [1, 2, 3])]⟩
theorem bad_circulation_amount_verdict : bad_circulation_amount.faults = [.sumMismatch] := by decide +kernel

def bad_forest_negative : ForestCert 4 :=
  ⟨#v[#v[0, 1, 2, 3], #v[4, 0, -1, 0], #v[5, 0, 0, 0], #v[6, 0, 0, 0]],
   #v[0, 0, 0, 0]⟩
theorem bad_forest_negative_verdict : bad_forest_negative.faults = [.rateNegative] := by decide +kernel

def bad_forest_one_way : ForestCert 3 :=
  ⟨#v[#v[0, 0, 0], #v[5, 0, 1], #v[0, 7, 0]],
   #v[0, 0, 1]⟩
theorem bad_forest_one_way_verdict : bad_forest_one_way.faults = [.jumpNotUndoable] := by decide +kernel

def bad_forest_own_parent : ForestCert 4 :=
  ⟨#v[#v[0, 1, 0, 0], #v[3, 0, 0, 0], #v[0, 0, 0, 1/2], #v[0, 0, 2, 0]],
   #v[0, 0, 2, 2]⟩
theorem bad_forest_own_parent_verdict : bad_forest_own_parent.faults = [.parentOrder] := by decide +kernel

def bad_forest_ring : ForestCert 3 :=
  ⟨#v[#v[0, 2, 1], #v[5, 0, 1], #v[1, 7, 0]],
   #v[0, 0, 1]⟩
theorem bad_forest_ring_verdict : bad_forest_ring.faults = [.edgeOutsideForest] := by decide +kernel

end EqTransport.Suite
