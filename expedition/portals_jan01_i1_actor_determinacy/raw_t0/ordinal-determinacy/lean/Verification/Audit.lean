import Verification.Types
import Verification.Traversal

set_option maxRecDepth 8192
set_option maxHeartbeats 0 in
run_cmd verifyStrengthening #[
  ``UniversalDet.Stronger.paper,
  ``UniversalDet.Stronger.martin_part,
  ``UniversalDet.Stronger.with_extendibles,
  ``UniversalDet.Stronger.fine_failure,
  ``UniversalDet.Stronger.example_on_reals,
  ``UniversalDet.Stronger.transfer_at,
  ``UniversalDet.Stronger.fine_criterion,
  ``UniversalDet.Stronger.Category.union,
  ``UniversalDet.Stronger.Category.difference,
  ``UniversalDet.Stronger.Cone.proved,
  ``UniversalDet.Stronger.Cover.proved,
  ``UniversalDet.Stronger.Transfer.proved,
  ``UniversalDet.Stronger.Category.Consequences.avoid_meager,
  ``UniversalDet.Stronger.Category.Consequences.flip_iff,
  ``UniversalDet.Stronger.Category.Consequences.flip_real,
  ``UniversalDet.Stronger.Category.Consequences.initial,
  ``UniversalDet.Stronger.Category.Consequences.translate_meager,
  ``UniversalDet.Stronger.Category.Consequences.translate_nowhere,
  ``UniversalDet.Stronger.Category.Consequences.union_meager,
  ``UniversalDet.Stronger.Category.CylinderSection.applyThree,
  ``UniversalDet.Stronger.Category.CylinderSection.bad_fn,
  ``UniversalDet.Stronger.Category.CylinderSection.bad_nowhere,
  ``UniversalDet.Stronger.Category.CylinderSection.except_fn,
  ``UniversalDet.Stronger.Category.CylinderSection.except_nowhere,
  ``UniversalDet.Stronger.Category.CylinderSection.often_of_cover,
  ``UniversalDet.Stronger.Category.CylinderSection.prefix_rel,
  ``UniversalDet.Stronger.Category.Fusion.Extends.trans,
  ``UniversalDet.Stronger.Category.Fusion.advance_fn,
  ``UniversalDet.Stronger.Category.Fusion.chain,
  ``UniversalDet.Stronger.Category.Fusion.limit,
  ``UniversalDet.Stronger.Category.Fusion.path_spec,
  ``UniversalDet.Stronger.Category.Fusion.step_good,
  ``UniversalDet.Stronger.Category.available_rel,
  ``UniversalDet.Stronger.Category.baire,
  ``UniversalDet.Stronger.Category.code,
  ``UniversalDet.Stronger.Category.combine,
  ``UniversalDet.Stronger.Category.common_length,
  ``UniversalDet.Stronger.Category.counter_mem,
  ``UniversalDet.Stronger.Category.decision,
  ``UniversalDet.Stronger.Category.dense,
  ``UniversalDet.Stronger.Category.encode,
  ``UniversalDet.Stronger.Category.exchange,
  ``UniversalDet.Stronger.Category.good_rel,
  ``UniversalDet.Stronger.Category.hd_fn,
  ``UniversalDet.Stronger.Category.hd_mem,
  ``UniversalDet.Stronger.Category.hd_num,
  ``UniversalDet.Stronger.Category.history_all,
  ``UniversalDet.Stronger.Category.history_fn,
  ``UniversalDet.Stronger.Category.in_wins,
  ``UniversalDet.Stronger.Category.least_fn,
  ``UniversalDet.Stronger.Category.least_mem,
  ``UniversalDet.Stronger.Category.least_nat,
  ``UniversalDet.Stronger.Category.length_fn,
  ``UniversalDet.Stronger.Category.length_history,
  ``UniversalDet.Stronger.Category.nowhere_join,
  ``UniversalDet.Stronger.Category.orbit_unique,
  ``UniversalDet.Stronger.Category.orbit_val,
  ``UniversalDet.Stronger.Category.other_fn,
  ``UniversalDet.Stronger.Category.other_mem,
  ``UniversalDet.Stronger.Category.out_wins,
  ``UniversalDet.Stronger.Category.payoff,
  ``UniversalDet.Stronger.Category.play_mem,
  ``UniversalDet.Stronger.Category.played,
  ``UniversalDet.Stronger.Category.read_play,
  ``UniversalDet.Stronger.Category.real_fn,
  ``UniversalDet.Stronger.Category.reply_eq,
  ``UniversalDet.Stronger.Category.reply_mem,
  ``UniversalDet.Stronger.Category.reply_tm,
  ``UniversalDet.Stronger.Category.represent,
  ``UniversalDet.Stronger.Category.sample_fn,
  ``UniversalDet.Stronger.Category.sample_mem,
  ``UniversalDet.Stronger.Category.says_rel,
  ``UniversalDet.Stronger.Category.sections,
  ``UniversalDet.Stronger.Category.splice_hi,
  ``UniversalDet.Stronger.Category.splice_lo,
  ``UniversalDet.Stronger.Category.splice_mem,
  ``UniversalDet.Stronger.Category.tl_fn,
  ``UniversalDet.Stronger.Category.tl_mem,
  ``UniversalDet.Stronger.Category.tl_num,
  ``UniversalDet.Stronger.Category.unique,
  ``UniversalDet.Stronger.Category.walk_eq,
  ``UniversalDet.Stronger.Category.walk_fn,
  ``UniversalDet.Stronger.Category.walk_tm,
  ``UniversalDet.Stronger.Category.writes,
  ``UniversalDet.Stronger.Category.writes_rel,
  ``UniversalDet.Stronger.Cone.arena_iff,
  ``UniversalDet.Stronger.Cone.cert_codes,
  ``UniversalDet.Stronger.Cone.certificate_exists,
  ``UniversalDet.Stronger.Cone.code_inj,
  ``UniversalDet.Stronger.Cone.code_next,
  ``UniversalDet.Stronger.Cone.computes_play,
  ``UniversalDet.Stronger.Cone.decide_recursive,
  ``UniversalDet.Stronger.Cone.digits_bit,
  ``UniversalDet.Stronger.Cone.digits_real,
  ``UniversalDet.Stronger.Cone.extracts,
  ``UniversalDet.Stronger.Cone.first_match,
  ``UniversalDet.Stronger.Cone.legal,
  ``UniversalDet.Stronger.Cone.len_eq,
  ``UniversalDet.Stronger.Cone.mix_prim,
  ``UniversalDet.Stronger.Cone.moves_recursive,
  ``UniversalDet.Stronger.Cone.negative_real,
  ``UniversalDet.Stronger.Cone.negative_zero,
  ``UniversalDet.Stronger.Cone.read_move,
  ``UniversalDet.Stronger.Cone.second_match,
  ``UniversalDet.Stronger.Cone.send_old,
  ``UniversalDet.Stronger.Cone.send_val,
  ``UniversalDet.Stronger.Cone.state_recursive,
  ``UniversalDet.Stronger.Cone.step_recursive,
  ``UniversalDet.Stronger.Cone.val_inj,
  ``UniversalDet.Stronger.Cone.val_spec,
  ``UniversalDet.Stronger.Cover.code,
  ``UniversalDet.Stronger.Cover.from_graphs,
  ``UniversalDet.Stronger.Cover.image_cover,
  ``UniversalDet.Stronger.Cover.image_exact,
  ``UniversalDet.Stronger.Cover.realize,
  ``UniversalDet.Stronger.Cover.reflect,
  ``UniversalDet.Stronger.Transfer.detect,
  ``UniversalDet.Stronger.Transfer.detect_code,
  ``UniversalDet.Stronger.Transfer.from_approximation,
  ``UniversalDet.Stronger.Transfer.full,
  ``UniversalDet.Stronger.Transfer.graph,
  ``UniversalDet.Stronger.Transfer.move,
  ``UniversalDet.Stronger.Transfer.power_trace,
  ``UniversalDet.Stronger.Transfer.pull,
  ``UniversalDet.Stronger.Transfer.rank_trace,
  ``UniversalDet.Stronger.Transfer.restrict,
  ``UniversalDet.Stronger.Transfer.restricted_test,
  ``UniversalDet.Stronger.Transfer.trace,
  ``UniversalDet.Stronger.Transfer.unbounded,
  ``UniversalDet.Stronger.club,
  ``UniversalDet.Stronger.on_pair,
  ``UniversalDet.Stronger.relative,
  ``UniversalDet.Stronger.transfer,
  ``UniversalDet.Unified.paper,
  ``UniversalDet.Unified.canonical,
  ``UniversalDet.Unified.joint,
  ``UniversalDet.Unified.jointWithBasis,
  ``UniversalDet.Unified.assemble,
  ``UniversalDet.Unified.parameterGames,
  ``UniversalDet.Unified.sequenceGames,
  ``UniversalDet.Unified.lists,
  ``UniversalDet.Unified.captureFrom]
#print UniversalDet.Vopenka
#print UniversalDet.ModelsZF
#print UniversalDet.ExtendibleIn
#print UniversalDet.UnboundedExtendibles
#print UniversalDet.Approx.SmallIn
#print UniversalDet.Approx.Property
#print UniversalDet.Approx.Surjects
#print UniversalDet.TA.Application.Cover
#print UniversalDet.TA.Application.Inaccessible
#print UniversalDet.TA.Application.Inner
#print UniversalDet.TA.Application.Hamkins39
#print UniversalDet.Foundations.Berkeley.N
#print UniversalDet.Integration.Joint
#print UniversalDet.Integration.Core
#print UniversalDet.Integration.MartinPart
#print UniversalDet.Integration.Joined
#print UniversalDet.Unified.ParameterGames
#print UniversalDet.Unified.SequenceGames
#print UniversalDet.Forcing.DC
#print UniversalDet.Weak.Universal
#print UniversalDet.WinnerIn
#print UniversalDet.Boundary.AD
#print UniversalDet.Boundary.CategoryUnion
#print UniversalDet.Boundary.CategoryDifference
#print UniversalDet.Boundary.ConeTheorem
#print UniversalDet.Boundary.push
#print UniversalDet.Boundary.height
#print UniversalDet.Boundary.Commute
#print UniversalDet.TA.Fine
#print UniversalDet.TA.Normal
#print UniversalDet.TA.Total
#print UniversalDet.Boundary.Cantor
#print UniversalDet.Boundary.Meager
#print UniversalDet.Boundary.Nowhere
#print UniversalDet.Boundary.prefixEq
#print UniversalDet.Boundary.degrees
#print UniversalDet.Boundary.martin
#print UniversalDet.Boundary.Criterion
#print UniversalDet.Boundary.ClosedUnder
#print UniversalDet.Boundary.AllCommute
#print UniversalDet.Boundary.AllCompare
#print UniversalDet.Boundary.Square
#print UniversalDet.Boundary.ProductTest
#print UniversalDet.Boundary.RealUA
#print UniversalDet.Boundary.Wellorderable
#print UniversalDet.Boundary.Theta
#print UniversalDet.Boundary.OmegaOne
#print UniversalDet.Boundary.ImageOf
#print UniversalDet.Boundary.Sacks
#print UniversalDet.Boundary.Solovay
#print UniversalDet.Boundary.Goldberg420
#print UniversalDet.TA.IsMeasure
#print UniversalDet.TA.FineMeasure
#print UniversalDet.TA.quasi
#print UniversalDet.Search.Code.Small.CountableIn
#print UniversalDet.Stronger.ExampleOnReals
#print UniversalDet.Stronger.Category.Often
#print UniversalDet.Stronger.Category.Dense
#print UniversalDet.Stronger.Category.Good
#print UniversalDet.Stronger.Category.Writes
#print UniversalDet.Stronger.Category.Consequences.earlier
#print UniversalDet.Stronger.Transfer.Detect
#print UniversalDet.Stronger.Cover.Covers
#print axioms UniversalDet.Stronger.paper
#print axioms UniversalDet.Stronger.martin_part
#print axioms UniversalDet.Stronger.with_extendibles
#print axioms UniversalDet.Stronger.fine_failure
#print axioms UniversalDet.Stronger.example_on_reals
#print axioms UniversalDet.Stronger.transfer_at
#print axioms UniversalDet.Stronger.fine_criterion
#print axioms UniversalDet.Stronger.Category.union
#print axioms UniversalDet.Stronger.Category.difference
#print axioms UniversalDet.Stronger.Cone.proved
#print axioms UniversalDet.Stronger.Cover.proved
#print axioms UniversalDet.Stronger.Transfer.proved
#print axioms UniversalDet.Stronger.Category.Consequences.avoid_meager
#print axioms UniversalDet.Stronger.Category.Consequences.flip_iff
#print axioms UniversalDet.Stronger.Category.Consequences.flip_real
#print axioms UniversalDet.Stronger.Category.Consequences.initial
#print axioms UniversalDet.Stronger.Category.Consequences.translate_meager
#print axioms UniversalDet.Stronger.Category.Consequences.translate_nowhere
#print axioms UniversalDet.Stronger.Category.Consequences.union_meager
#print axioms UniversalDet.Stronger.Category.CylinderSection.applyThree
#print axioms UniversalDet.Stronger.Category.CylinderSection.bad_fn
#print axioms UniversalDet.Stronger.Category.CylinderSection.bad_nowhere
#print axioms UniversalDet.Stronger.Category.CylinderSection.except_fn
#print axioms UniversalDet.Stronger.Category.CylinderSection.except_nowhere
#print axioms UniversalDet.Stronger.Category.CylinderSection.often_of_cover
#print axioms UniversalDet.Stronger.Category.CylinderSection.prefix_rel
#print axioms UniversalDet.Stronger.Category.Fusion.Extends.trans
#print axioms UniversalDet.Stronger.Category.Fusion.advance_fn
#print axioms UniversalDet.Stronger.Category.Fusion.chain
#print axioms UniversalDet.Stronger.Category.Fusion.limit
#print axioms UniversalDet.Stronger.Category.Fusion.path_spec
#print axioms UniversalDet.Stronger.Category.Fusion.step_good
#print axioms UniversalDet.Stronger.Category.available_rel
#print axioms UniversalDet.Stronger.Category.baire
#print axioms UniversalDet.Stronger.Category.code
#print axioms UniversalDet.Stronger.Category.combine
#print axioms UniversalDet.Stronger.Category.common_length
#print axioms UniversalDet.Stronger.Category.counter_mem
#print axioms UniversalDet.Stronger.Category.decision
#print axioms UniversalDet.Stronger.Category.dense
#print axioms UniversalDet.Stronger.Category.encode
#print axioms UniversalDet.Stronger.Category.exchange
#print axioms UniversalDet.Stronger.Category.good_rel
#print axioms UniversalDet.Stronger.Category.hd_fn
#print axioms UniversalDet.Stronger.Category.hd_mem
#print axioms UniversalDet.Stronger.Category.hd_num
#print axioms UniversalDet.Stronger.Category.history_all
#print axioms UniversalDet.Stronger.Category.history_fn
#print axioms UniversalDet.Stronger.Category.in_wins
#print axioms UniversalDet.Stronger.Category.least_fn
#print axioms UniversalDet.Stronger.Category.least_mem
#print axioms UniversalDet.Stronger.Category.least_nat
#print axioms UniversalDet.Stronger.Category.length_fn
#print axioms UniversalDet.Stronger.Category.length_history
#print axioms UniversalDet.Stronger.Category.nowhere_join
#print axioms UniversalDet.Stronger.Category.orbit_unique
#print axioms UniversalDet.Stronger.Category.orbit_val
#print axioms UniversalDet.Stronger.Category.other_fn
#print axioms UniversalDet.Stronger.Category.other_mem
#print axioms UniversalDet.Stronger.Category.out_wins
#print axioms UniversalDet.Stronger.Category.payoff
#print axioms UniversalDet.Stronger.Category.play_mem
#print axioms UniversalDet.Stronger.Category.played
#print axioms UniversalDet.Stronger.Category.read_play
#print axioms UniversalDet.Stronger.Category.real_fn
#print axioms UniversalDet.Stronger.Category.reply_eq
#print axioms UniversalDet.Stronger.Category.reply_mem
#print axioms UniversalDet.Stronger.Category.reply_tm
#print axioms UniversalDet.Stronger.Category.represent
#print axioms UniversalDet.Stronger.Category.sample_fn
#print axioms UniversalDet.Stronger.Category.sample_mem
#print axioms UniversalDet.Stronger.Category.says_rel
#print axioms UniversalDet.Stronger.Category.sections
#print axioms UniversalDet.Stronger.Category.splice_hi
#print axioms UniversalDet.Stronger.Category.splice_lo
#print axioms UniversalDet.Stronger.Category.splice_mem
#print axioms UniversalDet.Stronger.Category.tl_fn
#print axioms UniversalDet.Stronger.Category.tl_mem
#print axioms UniversalDet.Stronger.Category.tl_num
#print axioms UniversalDet.Stronger.Category.unique
#print axioms UniversalDet.Stronger.Category.walk_eq
#print axioms UniversalDet.Stronger.Category.walk_fn
#print axioms UniversalDet.Stronger.Category.walk_tm
#print axioms UniversalDet.Stronger.Category.writes
#print axioms UniversalDet.Stronger.Category.writes_rel
#print axioms UniversalDet.Stronger.Cone.arena_iff
#print axioms UniversalDet.Stronger.Cone.cert_codes
#print axioms UniversalDet.Stronger.Cone.certificate_exists
#print axioms UniversalDet.Stronger.Cone.code_inj
#print axioms UniversalDet.Stronger.Cone.code_next
#print axioms UniversalDet.Stronger.Cone.computes_play
#print axioms UniversalDet.Stronger.Cone.decide_recursive
#print axioms UniversalDet.Stronger.Cone.digits_bit
#print axioms UniversalDet.Stronger.Cone.digits_real
#print axioms UniversalDet.Stronger.Cone.extracts
#print axioms UniversalDet.Stronger.Cone.first_match
#print axioms UniversalDet.Stronger.Cone.legal
#print axioms UniversalDet.Stronger.Cone.len_eq
#print axioms UniversalDet.Stronger.Cone.mix_prim
#print axioms UniversalDet.Stronger.Cone.moves_recursive
#print axioms UniversalDet.Stronger.Cone.negative_real
#print axioms UniversalDet.Stronger.Cone.negative_zero
#print axioms UniversalDet.Stronger.Cone.read_move
#print axioms UniversalDet.Stronger.Cone.second_match
#print axioms UniversalDet.Stronger.Cone.send_old
#print axioms UniversalDet.Stronger.Cone.send_val
#print axioms UniversalDet.Stronger.Cone.state_recursive
#print axioms UniversalDet.Stronger.Cone.step_recursive
#print axioms UniversalDet.Stronger.Cone.val_inj
#print axioms UniversalDet.Stronger.Cone.val_spec
#print axioms UniversalDet.Stronger.Cover.code
#print axioms UniversalDet.Stronger.Cover.from_graphs
#print axioms UniversalDet.Stronger.Cover.image_cover
#print axioms UniversalDet.Stronger.Cover.image_exact
#print axioms UniversalDet.Stronger.Cover.realize
#print axioms UniversalDet.Stronger.Cover.reflect
#print axioms UniversalDet.Stronger.Transfer.detect
#print axioms UniversalDet.Stronger.Transfer.detect_code
#print axioms UniversalDet.Stronger.Transfer.from_approximation
#print axioms UniversalDet.Stronger.Transfer.full
#print axioms UniversalDet.Stronger.Transfer.graph
#print axioms UniversalDet.Stronger.Transfer.move
#print axioms UniversalDet.Stronger.Transfer.power_trace
#print axioms UniversalDet.Stronger.Transfer.pull
#print axioms UniversalDet.Stronger.Transfer.rank_trace
#print axioms UniversalDet.Stronger.Transfer.restrict
#print axioms UniversalDet.Stronger.Transfer.restricted_test
#print axioms UniversalDet.Stronger.Transfer.trace
#print axioms UniversalDet.Stronger.Transfer.unbounded
#print axioms UniversalDet.Stronger.club
#print axioms UniversalDet.Stronger.on_pair
#print axioms UniversalDet.Stronger.relative
#print axioms UniversalDet.Stronger.transfer
#print axioms UniversalDet.Unified.paper
#print axioms UniversalDet.Unified.canonical
#print axioms UniversalDet.Unified.joint
#print axioms UniversalDet.Unified.jointWithBasis
#print axioms UniversalDet.Unified.assemble
#print axioms UniversalDet.Unified.parameterGames
#print axioms UniversalDet.Unified.sequenceGames
#print axioms UniversalDet.Unified.lists
#print axioms UniversalDet.Unified.captureFrom
