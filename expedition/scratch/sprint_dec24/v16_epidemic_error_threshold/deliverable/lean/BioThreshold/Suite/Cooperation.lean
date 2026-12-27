import BioThreshold.Checker
/- Written by verify_bio_threshold.py. The kernel recomputes every verdict. -/
namespace BioThreshold.Suite

/-! ### Genuine certificates -/

def raf_ring : RafCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩, ⟨[4, 5], [6], [2]⟩, ⟨[2, 2], [7], [8]⟩],
   [0, 1, 2]⟩
theorem raf_ring_verdict : raf_ring.faults = [] := by decide +kernel
theorem raf_ring_claim : raf_ring.Claim := raf_ring.sound raf_ring_verdict

def raf_pair : RafCert :=
  ⟨[0, 1, 2],
   [⟨[0], [3], [4]⟩, ⟨[1, 3], [4], [3]⟩, ⟨[4], [5], [9]⟩, ⟨[5], [9], [4]⟩],
   [0, 1, 2, 3]⟩
theorem raf_pair_verdict : raf_pair.faults = [] := by decide +kernel
theorem raf_pair_claim : raf_pair.Claim := raf_pair.sound raf_pair_verdict

def raf_two_loops : RafCert :=
  ⟨[0, 1],
   [⟨[0], [2], [3]⟩, ⟨[0, 2], [3], [2]⟩, ⟨[1], [4], [5]⟩, ⟨[4], [5], [4]⟩, ⟨[6], [7], [2]⟩],
   [0, 1, 2, 3]⟩
theorem raf_two_loops_verdict : raf_two_loops.faults = [] := by decide +kernel
theorem raf_two_loops_claim : raf_two_loops.Claim := raf_two_loops.sound raf_two_loops_verdict

def obstruction_ring : ObstructionCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [6]⟩],
   [[0, 1, 2, 3, 4], [0, 1, 2, 3], [0, 1]]⟩
theorem obstruction_ring_verdict : obstruction_ring.faults = [] := by decide +kernel
theorem obstruction_ring_claim : obstruction_ring.Claim := obstruction_ring.sound obstruction_ring_verdict

def obstruction_starved : ObstructionCert :=
  ⟨[0],
   [⟨[1], [2], [2]⟩, ⟨[2], [1], [1]⟩],
   [[0]]⟩
theorem obstruction_starved_verdict : obstruction_starved.faults = [] := by decide +kernel
theorem obstruction_starved_claim : obstruction_starved.Claim := obstruction_starved.sound obstruction_starved_verdict

def parasite_rare : ParasiteCert :=
  ⟨1,
   2,
   99,
   1,
   1000,
   99199/19701⟩
theorem parasite_rare_verdict : parasite_rare.faults = [] := by decide +kernel
theorem parasite_rare_claim : parasite_rare.Claim := parasite_rare.sound parasite_rare_verdict

def parasite_strong : ParasiteCert :=
  ⟨1/2,
   3,
   1,
   1,
   50,
   51⟩
theorem parasite_strong_verdict : parasite_strong.faults = [] := by decide +kernel
theorem parasite_strong_claim : parasite_strong.Claim := parasite_strong.sound parasite_strong_verdict

def parasite_only : ParasiteCert :=
  ⟨0,
   1,
   10,
   1,
   100,
   1011/110⟩
theorem parasite_only_verdict : parasite_only.faults = [] := by decide +kernel
theorem parasite_only_claim : parasite_only.Claim := parasite_only.sound parasite_only_verdict

def cells_rescue : CellsCert :=
  ⟨1,
   2,
   [(1, 9/10), (1, 1/10)],
   1/2,
   91/159,
   4/25,
   1/12,
   4/25,
   9/200,
   true⟩
theorem cells_rescue_verdict : cells_rescue.faults = [] := by decide +kernel
theorem cells_rescue_claim : cells_rescue.Claim := cells_rescue.sound cells_rescue_verdict

def cells_too_even : CellsCert :=
  ⟨1,
   2,
   [(1, 3/5), (1, 2/5)],
   1/2,
   38/87,
   1/100,
   1/12,
   1/100,
   3/25,
   false⟩
theorem cells_too_even_verdict : cells_too_even.faults = [] := by decide +kernel
theorem cells_too_even_claim : cells_too_even.Claim := cells_too_even.sound cells_too_even_verdict

def cells_edge : CellsCert :=
  ⟨1,
   5/3,
   [(1, 3/4), (1, 1/4)],
   1/2,
   1/2,
   1/16,
   1/16,
   1/16,
   1/16,
   false⟩
theorem cells_edge_verdict : cells_edge.faults = [] := by decide +kernel
theorem cells_edge_claim : cells_edge.Claim := cells_edge.sound cells_edge_verdict

def cells_unequal : CellsCert :=
  ⟨1/2,
   1,
   [(3, 1/6), (1, 1), (2, 1/2)],
   5/12,
   79/185,
   13/144,
   175/2448,
   23/576,
   23/864,
   true⟩
theorem cells_unequal_verdict : cells_unequal.faults = [] := by decide +kernel
theorem cells_unequal_claim : cells_unequal.Claim := cells_unequal.sound cells_unequal_verdict

def price_rises : PriceCert :=
  ⟨[⟨1, 4, 4/5, 3/4⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   31/50,
   9/20,
   3/20,
   true⟩
theorem price_rises_verdict : price_rises.faults = [] := by decide +kernel
theorem price_rises_claim : price_rises.Claim := price_rises.sound price_rises_verdict

def price_falls : PriceCert :=
  ⟨[⟨1, 11/10, 4/5, 3/5⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   38/105,
   3/200,
   4/25,
   false⟩
theorem price_falls_verdict : price_falls.faults = [] := by decide +kernel
theorem price_falls_claim : price_falls.Claim := price_falls.sound price_falls_verdict

def founder_few : FounderCert :=
  ⟨1,
   2,
   3,
   1/10,
   7/58,
   true,
   1/10⟩
theorem founder_few_verdict : founder_few.faults = [] := by decide +kernel
theorem founder_few_claim : founder_few.Claim := founder_few.sound founder_few_verdict

def founder_many : FounderCert :=
  ⟨1,
   2,
   20,
   1/2,
   61/139,
   false,
   1/19⟩
theorem founder_many_verdict : founder_many.faults = [] := by decide +kernel
theorem founder_many_claim : founder_many.Claim := founder_many.sound founder_many_verdict

def founder_edge : FounderCert :=
  ⟨1,
   2,
   5,
   1/4,
   1/4,
   false,
   1/4⟩
theorem founder_edge_verdict : founder_edge.faults = [] := by decide +kernel
theorem founder_edge_claim : founder_edge.Claim := founder_edge.sound founder_edge_verdict

/-! ### Tampered certificates -/

def bad_raf_empty : RafCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩, ⟨[4, 5], [6], [2]⟩, ⟨[2, 2], [7], [8]⟩],
   []⟩
theorem bad_raf_empty_verdict : bad_raf_empty.faults = [.emptyClaim, .maximalMismatch] := by decide +kernel

def bad_raf_index : RafCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩, ⟨[4, 5], [6], [2]⟩, ⟨[2, 2], [7], [8]⟩],
   [0, 1, 5]⟩
theorem bad_raf_index_verdict : bad_raf_index.faults = [.indexRange, .maximalMismatch] := by decide +kernel

def bad_raf_extra : RafCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩, ⟨[4, 5], [6], [2]⟩, ⟨[2, 2], [7], [8]⟩],
   [0, 1, 2, 3]⟩
theorem bad_raf_extra_verdict : bad_raf_extra.faults = [.maximalMismatch] := by decide +kernel

def bad_raf_partial : RafCert :=
  ⟨[0, 1],
   [⟨[0], [2], [3]⟩, ⟨[0, 2], [3], [2]⟩, ⟨[1], [4], [5]⟩, ⟨[4], [5], [4]⟩, ⟨[6], [7], [2]⟩],
   [0, 1]⟩
theorem bad_raf_partial_verdict : bad_raf_partial.faults = [.maximalMismatch] := by decide +kernel

def bad_raf_food : RafCert :=
  ⟨[0],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩, ⟨[4, 5], [6], [2]⟩, ⟨[2, 2], [7], [8]⟩],
   [0, 1, 2]⟩
theorem bad_raf_food_verdict : bad_raf_food.faults = [.maximalMismatch] := by decide +kernel

def bad_obstruction_open : ObstructionCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [6]⟩],
   [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1]]⟩
theorem bad_obstruction_open_verdict : bad_obstruction_open.faults = [.stageNotClosed] := by decide +kernel

def bad_obstruction_partial : ObstructionCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [6]⟩],
   [[0, 1, 2, 3, 4]]⟩
theorem bad_obstruction_partial_verdict : bad_obstruction_partial.faults = [.notPeeled] := by decide +kernel

def bad_obstruction_real_raf : ObstructionCert :=
  ⟨[0, 1],
   [⟨[0, 1], [2], [4]⟩, ⟨[2, 0], [3], [2]⟩, ⟨[3, 1], [4], [3]⟩],
   [[0, 1, 2, 3, 4], [0, 1, 2, 3], [0, 1]]⟩
theorem bad_obstruction_real_raf_verdict : bad_obstruction_real_raf.faults = [.stageNotClosed] := by decide +kernel

def bad_parasite_order : ParasiteCert :=
  ⟨1,
   1,
   10,
   1,
   100,
   1/10⟩
theorem bad_parasite_order_verdict : bad_parasite_order.faults = [.benefitOrder] := by decide +kernel

def bad_parasite_population : ParasiteCert :=
  ⟨0,
   1,
   10,
   0,
   100,
   0⟩
theorem bad_parasite_population_verdict : bad_parasite_population.faults = [.populationRange] := by decide +kernel

def bad_parasite_bound : ParasiteCert :=
  ⟨1,
   2,
   99,
   1,
   1000,
   6⟩
theorem bad_parasite_bound_verdict : bad_parasite_bound.faults = [.boundMismatch] := by decide +kernel

def bad_cells_order : CellsCert :=
  ⟨1,
   1,
   [(1, 3/4), (1, 1/4)],
   1/2,
   13/24,
   1/16,
   0,
   1/16,
   0,
   true⟩
theorem bad_cells_order_verdict : bad_cells_order.faults = [.benefitOrder] := by decide +kernel

def bad_cells_range : CellsCert :=
  ⟨1,
   2,
   [(1, 11/10), (1, 1/10)],
   1/2,
   91/159,
   4/25,
   1/12,
   4/25,
   9/200,
   true⟩
theorem bad_cells_range_verdict : bad_cells_range.faults = [.cellRange, .meanMismatch, .nextMismatch, .varianceMismatch, .covarianceMismatch, .lossMismatch] := by decide +kernel

def bad_cells_mean : CellsCert :=
  ⟨1,
   2,
   [(1, 9/10), (1, 1/10)],
   3/5,
   91/159,
   4/25,
   1/12,
   4/25,
   9/200,
   true⟩
theorem bad_cells_mean_verdict : bad_cells_mean.faults = [.meanMismatch, .thresholdMismatch] := by decide +kernel

def bad_cells_pool : CellsCert :=
  ⟨1,
   2,
   [(1, 1), (2, 1)],
   1,
   1,
   0,
   0,
   0,
   0,
   false⟩
theorem bad_cells_pool_verdict : bad_cells_pool.faults = [.poolRange] := by decide +kernel

def bad_cells_next : CellsCert :=
  ⟨1,
   2,
   [(1, 9/10), (1, 1/10)],
   1/2,
   3/5,
   4/25,
   1/12,
   4/25,
   9/200,
   true⟩
theorem bad_cells_next_verdict : bad_cells_next.faults = [.nextMismatch] := by decide +kernel

def bad_cells_spread : CellsCert :=
  ⟨1,
   2,
   [(1, 3/5), (1, 2/5)],
   1/2,
   38/87,
   1/20,
   1/12,
   1/100,
   3/25,
   false⟩
theorem bad_cells_spread_verdict : bad_cells_spread.faults = [.varianceMismatch] := by decide +kernel

def bad_cells_threshold : CellsCert :=
  ⟨1,
   2,
   [(1, 3/5), (1, 2/5)],
   1/2,
   38/87,
   1/100,
   1/50,
   1/100,
   3/25,
   false⟩
theorem bad_cells_threshold_verdict : bad_cells_threshold.faults = [.thresholdMismatch] := by decide +kernel

def bad_cells_covariance : CellsCert :=
  ⟨1,
   2,
   [(1, 9/10), (1, 1/10)],
   1/2,
   91/159,
   4/25,
   1/12,
   1/2,
   9/200,
   true⟩
theorem bad_cells_covariance_verdict : bad_cells_covariance.faults = [.covarianceMismatch] := by decide +kernel

def bad_cells_loss : CellsCert :=
  ⟨1,
   2,
   [(1, 9/10), (1, 1/10)],
   1/2,
   91/159,
   4/25,
   1/12,
   4/25,
   0,
   true⟩
theorem bad_cells_loss_verdict : bad_cells_loss.faults = [.lossMismatch] := by decide +kernel

def bad_cells_verdict : CellsCert :=
  ⟨1,
   5/3,
   [(1, 3/4), (1, 1/4)],
   1/2,
   1/2,
   1/16,
   1/16,
   1/16,
   1/16,
   true⟩
theorem bad_cells_verdict_verdict : bad_cells_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_price_range : PriceCert :=
  ⟨[⟨-1, 4, 4/5, 3/4⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   31/50,
   9/20,
   3/20,
   true⟩
theorem bad_price_range_verdict : bad_price_range.faults = [.cellRange, .meanMismatch, .nextMismatch, .covarianceMismatch, .lossMismatch] := by decide +kernel

def bad_price_before : PriceCert :=
  ⟨[⟨1, 4, 4/5, 3/4⟩, ⟨1, 1, 1/5, 1/10⟩],
   2/5,
   31/50,
   9/20,
   3/20,
   true⟩
theorem bad_price_before_verdict : bad_price_before.faults = [.meanMismatch] := by decide +kernel

def bad_price_after : PriceCert :=
  ⟨[⟨1, 4, 4/5, 3/4⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   1/2,
   9/20,
   3/20,
   true⟩
theorem bad_price_after_verdict : bad_price_after.faults = [.nextMismatch] := by decide +kernel

def bad_price_covariance : PriceCert :=
  ⟨[⟨1, 11/10, 4/5, 3/5⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   38/105,
   1/5,
   4/25,
   false⟩
theorem bad_price_covariance_verdict : bad_price_covariance.faults = [.covarianceMismatch, .verdictMismatch] := by decide +kernel

def bad_price_loss : PriceCert :=
  ⟨[⟨1, 11/10, 4/5, 3/5⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   38/105,
   3/200,
   1/100,
   false⟩
theorem bad_price_loss_verdict : bad_price_loss.faults = [.lossMismatch, .verdictMismatch] := by decide +kernel

def bad_price_verdict : PriceCert :=
  ⟨[⟨1, 11/10, 4/5, 3/5⟩, ⟨1, 1, 1/5, 1/10⟩],
   1/2,
   38/105,
   3/200,
   4/25,
   true⟩
theorem bad_price_verdict_verdict : bad_price_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_founder_order : FounderCert :=
  ⟨2,
   2,
   3,
   1/10,
   3/20,
   true,
   1/10⟩
theorem bad_founder_order_verdict : bad_founder_order.faults = [.benefitOrder] := by decide +kernel

def bad_founder_none : FounderCert :=
  ⟨1,
   2,
   0,
   1/10,
   7/58,
   true,
   1/10⟩
theorem bad_founder_none_verdict : bad_founder_none.faults = [.founderRange, .nextMismatch] := by decide +kernel

def bad_founder_pool : FounderCert :=
  ⟨1,
   2,
   3,
   1,
   1,
   false,
   1/10⟩
theorem bad_founder_pool_verdict : bad_founder_pool.faults = [.poolRange] := by decide +kernel

def bad_founder_next : FounderCert :=
  ⟨1,
   2,
   3,
   1/10,
   1/5,
   true,
   1/10⟩
theorem bad_founder_next_verdict : bad_founder_next.faults = [.nextMismatch] := by decide +kernel

def bad_founder_verdict : FounderCert :=
  ⟨1,
   2,
   5,
   1/4,
   1/4,
   true,
   1/4⟩
theorem bad_founder_verdict_verdict : bad_founder_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_founder_floor : FounderCert :=
  ⟨1,
   2,
   20,
   1/2,
   61/139,
   false,
   1/10⟩
theorem bad_founder_floor_verdict : bad_founder_floor.faults = [.floorFails] := by decide +kernel

end BioThreshold.Suite
