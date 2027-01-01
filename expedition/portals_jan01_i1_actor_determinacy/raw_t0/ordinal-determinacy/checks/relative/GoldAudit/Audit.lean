import GoldAudit.Contract
import GoldAudit.Traversal

open UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Measure UniversalDet.TA UniversalDet.Boundary UniversalDet.Forcing
set_option maxHeartbeats 0 in
run_cmd inspectGoldberg #[
  ``VerificationMaster.Goldberg.IndexBook.at_node,
  ``VerificationMaster.Goldberg.IndexBook.accessible,
  ``VerificationMaster.Goldberg.present_objects,
  ``VerificationMaster.Goldberg.Gloss.account,
  ``VerificationMaster.Goldberg.graph_on_eq,
  ``VerificationMaster.Goldberg.same_number,
  ``VerificationMaster.Goldberg.same_mark,
  ``VerificationMaster.Goldberg.Arena.all_depths,
  ``VerificationMaster.Goldberg.Arena.information,
  ``VerificationMaster.Goldberg.keyed_rel,
  ``VerificationMaster.Goldberg.Origin.full_key,
  ``VerificationMaster.Goldberg.all_ordinals,
  ``VerificationMaster.Goldberg.goldberg420,
  ``VerificationMaster.Goldberg.ordinal_ua,
  ``VerificationMaster.Goldberg.relative,
  ``VerificationMaster.Goldberg.ordinal_pair,
  ``VerificationMaster.Goldberg.fullDomain_code,
  ``VerificationMaster.Goldberg.fullDomain_zf,
  ``VerificationMaster.Goldberg.Window.full,
  ``VerificationMaster.Goldberg.full_square,
  ``VerificationMaster.Goldberg.rowOf_code,
  ``VerificationMaster.Goldberg.Window.rowOf_iff,
  ``VerificationMaster.Goldberg.hasStreams_code,
  ``VerificationMaster.Goldberg.all_streams,
  ``VerificationMaster.Goldberg.Window.streams_eq,
  ``VerificationMaster.Goldberg.records_iff,
  ``VerificationMaster.Goldberg.record_small,
  ``VerificationMaster.Goldberg.record_list,
  ``VerificationMaster.Goldberg.indexOf_injective,
  ``VerificationMaster.Goldberg.wording_at,
  ``VerificationMaster.Goldberg.marked_index,
  ``VerificationMaster.Goldberg.wording_marked,
  ``VerificationMaster.Goldberg.marked_in,
  ``VerificationMaster.Goldberg.cantor_names,
  ``VerificationMaster.Goldberg.signet_in,
  ``VerificationMaster.Goldberg.signet_names,
  ``VerificationMaster.Goldberg.Origin.finite_graphs,
  ``VerificationMaster.Goldberg.Origin.unpack,
  ``VerificationMaster.Goldberg.pair_project,
  ``VerificationMaster.Goldberg.crossed,
  ``VerificationMaster.Goldberg.analytic,
  ``VerificationMaster.Goldberg.AllNames.here,
  ``VerificationMaster.Goldberg.AllNames.make,
  ``VerificationMaster.Goldberg.AllNames.inside,
  ``VerificationMaster.Goldberg.AllNames.two,
  ``VerificationMaster.Goldberg.AllNames.ordered,
  ``VerificationMaster.Goldberg.Origin.ordinal_name,
  ``VerificationMaster.Goldberg.Origin.stage_name,
  ``VerificationMaster.Goldberg.reply,
  ``VerificationMaster.Goldberg.reply_at,
  ``VerificationMaster.Goldberg.indicates_code,
  ``VerificationMaster.Goldberg.indicates_iff,
  ``VerificationMaster.Goldberg.firstLaw_code,
  ``VerificationMaster.Goldberg.Window.firstLaw_iff,
  ``VerificationMaster.Goldberg.secondMove_code,
  ``VerificationMaster.Goldberg.outside,
  ``VerificationMaster.Goldberg.away_test,
  ``VerificationMaster.Goldberg.not_at,
  ``VerificationMaster.Goldberg.null_prefix,
  ``VerificationMaster.Goldberg.ask_all,
  ``VerificationMaster.Goldberg.tune_all,
  ``VerificationMaster.Goldberg.requests,
  ``VerificationMaster.Goldberg.routine_iff,
  ``VerificationMaster.Goldberg.add_test_iff,
  ``VerificationMaster.Goldberg.mul_test_iff,
  ``VerificationMaster.Goldberg.add_test_code,
  ``VerificationMaster.Goldberg.mul_test_code,
  ``VerificationMaster.Goldberg.cantor_index_code,
  ``VerificationMaster.Goldberg.cantor_index_iff,
  ``VerificationMaster.Goldberg.askFive_code,
  ``VerificationMaster.Goldberg.Window.pickEval,
  ``VerificationMaster.Goldberg.Window.askFive_iff,
  ``VerificationMaster.Goldberg.agreesOnBatch_code,
  ``VerificationMaster.Goldberg.Window.agreesOnBatch_iff,
  ``VerificationMaster.Goldberg.copy_code,
  ``VerificationMaster.Goldberg.copy_early,
  ``VerificationMaster.Goldberg.Growing.descending,
  ``VerificationMaster.Goldberg.Growing.every_tuple,
  ``VerificationMaster.Goldberg.Growing.assemble,
  ``VerificationMaster.Goldberg.assigned_rel,
  ``VerificationMaster.Goldberg.Origin.assignment_old,
  ``VerificationMaster.Goldberg.Origin.assignment_iff,
  ``VerificationMaster.Goldberg.Origin.assignment_value,
  ``VerificationMaster.Goldberg.Realizes.same_image,
  ``VerificationMaster.Goldberg.Realizes.member,
  ``VerificationMaster.Goldberg.Realizes.coincide,
  ``VerificationMaster.Goldberg.Realizes.contain,
  ``VerificationMaster.Goldberg.positive_set,
  ``VerificationMaster.Goldberg.admissible_old,
  ``VerificationMaster.Goldberg.admissible_qualified,
  ``VerificationMaster.Goldberg.admissible_of,
  ``VerificationMaster.Goldberg.empty_real,
  ``VerificationMaster.Goldberg.approximation,
  ``VerificationMaster.Goldberg.step,
  ``VerificationMaster.Goldberg.depth_step,
  ``VerificationMaster.Goldberg.depth_code,
  ``VerificationMaster.Goldberg.depth_in,
  ``VerificationMaster.Goldberg.Bare.depth,
  ``VerificationMaster.Goldberg.Passage.bare_down,
  ``VerificationMaster.Goldberg.bare_old,
  ``VerificationMaster.Goldberg.Desk.legal_rel,
  ``VerificationMaster.Goldberg.Desk.legal_iff,
  ``VerificationMaster.Goldberg.tuple_two,
  ``VerificationMaster.Goldberg.Desk.two,
  ``VerificationMaster.Goldberg.Desk.binary,
  ``VerificationMaster.Goldberg.Desk.hit_iff,
  ``VerificationMaster.Goldberg.Desk.hit_rel,
  ``VerificationMaster.Goldberg.bisim_test,
  ``VerificationMaster.Goldberg.same_set_test,
  ``VerificationMaster.Goldberg.found_in_test,
  ``VerificationMaster.Goldberg.bisim_sound,
  ``VerificationMaster.Goldberg.same_set,
  ``VerificationMaster.Goldberg.lookup,
  ``VerificationMaster.Goldberg.compare_blocks,
  ``VerificationMaster.Goldberg.live_fn,
  ``VerificationMaster.Goldberg.moment_fn,
  ``VerificationMaster.Goldberg.context_fn,
  ``VerificationMaster.Goldberg.code_board,
  ``VerificationMaster.Goldberg.initial,
  ``VerificationMaster.Goldberg.board_pred,
  ``VerificationMaster.Goldberg.depicts_iff,
  ``VerificationMaster.Goldberg.boardSeen_code,
  ``VerificationMaster.Goldberg.boardSeen_zf,
  ``VerificationMaster.Goldberg.Early.boardSeen_end,
  ``VerificationMaster.Goldberg.rawBoard_code,
  ``VerificationMaster.Goldberg.rawBoard_start,
  ``VerificationMaster.Goldberg.Window.board_points,
  ``VerificationMaster.Goldberg.Early.board_end,
  ``VerificationMaster.Goldberg.Passage.inject,
  ``VerificationMaster.Goldberg.Passage.short_book,
  ``VerificationMaster.Goldberg.Over.graph_down,
  ``VerificationMaster.Goldberg.book_of_game,
  ``VerificationMaster.Goldberg.book_positive,
  ``VerificationMaster.Goldberg.FullBook.input,
  ``VerificationMaster.Goldberg.FullBook.onto,
  ``VerificationMaster.Goldberg.FullBook.param,
  ``VerificationMaster.Goldberg.FullBook.val,
  ``VerificationMaster.Goldberg.FullBook.sample_prepare,
  ``VerificationMaster.Goldberg.Desk.origin_rel,
  ``VerificationMaster.Goldberg.ht_brief,
  ``VerificationMaster.Goldberg.local_examine,
  ``VerificationMaster.Goldberg.flag_iff,
  ``VerificationMaster.Goldberg.flag_simple,
  ``VerificationMaster.Goldberg.Reading.alphabet_seed,
  ``VerificationMaster.Goldberg.Reading.alphabet_definition,
  ``VerificationMaster.Goldberg.note_bound,
  ``VerificationMaster.Goldberg.represent,
  ``VerificationMaster.Goldberg.limit_support,
  ``VerificationMaster.Goldberg.bounded_supports,
  ``VerificationMaster.Goldberg.below_limit_successor,
  ``VerificationMaster.Goldberg.gather,
  ``VerificationMaster.Goldberg.File.stored,
  ``VerificationMaster.Goldberg.File.entries,
  ``VerificationMaster.Goldberg.File.yes,
  ``VerificationMaster.Goldberg.File.no,
  ``VerificationMaster.Goldberg.roster_fn,
  ``VerificationMaster.Goldberg.candidates_old,
  ``VerificationMaster.Goldberg.conforms.takes,
  ``VerificationMaster.Goldberg.agreesOn.preserves,
  ``VerificationMaster.Goldberg.canonicalLevels_code,
  ``VerificationMaster.Goldberg.levels_zf,
  ``VerificationMaster.Goldberg.Window.contains,
  ``VerificationMaster.Goldberg.carry_down,
  ``VerificationMaster.Goldberg.carry_up,
  ``VerificationMaster.Goldberg.Carry.derive,
  ``VerificationMaster.Goldberg.thread_fn,
  ``VerificationMaster.Goldberg.thread_real,
  ``VerificationMaster.Goldberg.read,
  ``VerificationMaster.Goldberg.recursive,
  ``VerificationMaster.Goldberg.cascade,
  ``VerificationMaster.Goldberg.stamped_mem,
  ``VerificationMaster.Goldberg.stamped_closed,
  ``VerificationMaster.Goldberg.listing_fn,
  ``VerificationMaster.Goldberg.relationOf_fn,
  ``VerificationMaster.Goldberg.hc_product,
  ``VerificationMaster.Goldberg.list_code,
  ``VerificationMaster.Goldberg.chart_code,
  ``VerificationMaster.Goldberg.Between.refl,
  ``VerificationMaster.Goldberg.Between.trans,
  ``VerificationMaster.Goldberg.region_fn,
  ``VerificationMaster.Goldberg.claims_fn,
  ``VerificationMaster.Goldberg.labels_fn,
  ``VerificationMaster.Goldberg.between_pred,
  ``VerificationMaster.Goldberg.recorded_account,
  ``VerificationMaster.Goldberg.records_sound,
  ``VerificationMaster.Goldberg.choices,
  ``VerificationMaster.Goldberg.mem_strata,
  ``VerificationMaster.Goldberg.Ledger.old,
  ``VerificationMaster.Goldberg.Ledger.display,
  ``VerificationMaster.Goldberg.Ledger.raised,
  ``VerificationMaster.Goldberg.Chronicle.rule,
  ``VerificationMaster.Goldberg.Ledger.build,
  ``VerificationMaster.Goldberg.next_ordinal,
  ``VerificationMaster.Goldberg.chronicle_old,
  ``VerificationMaster.Goldberg.origin_old,
  ``VerificationMaster.Goldberg.closed_game,
  ``VerificationMaster.Goldberg.closed_game_relative,
  ``VerificationMaster.Goldberg.local_test,
  ``VerificationMaster.Goldberg.equality,
  ``VerificationMaster.Goldberg.witness_bit,
  ``VerificationMaster.Goldberg.gameRules_code,
  ``VerificationMaster.Goldberg.directs_code,
  ``VerificationMaster.Goldberg.Window.reading,
  ``VerificationMaster.Goldberg.Window.power,
  ``VerificationMaster.Goldberg.cofinalLists.issued,
  ``VerificationMaster.Goldberg.roster_count,
  ``VerificationMaster.Goldberg.label_list,
  ``VerificationMaster.Goldberg.cofinalLists.candidate,
  ``VerificationMaster.Goldberg.Arena.tower,
  ``VerificationMaster.Goldberg.agreement,
  ``VerificationMaster.Goldberg.agrees,
  ``VerificationMaster.Goldberg.uniform_height,
  ``VerificationMaster.Goldberg.deck_old,
  ``VerificationMaster.Goldberg.file_entry,
  ``VerificationMaster.Goldberg.ContinuousAt.smaller,
  ``VerificationMaster.Goldberg.ContinuousAt.up,
  ``VerificationMaster.Goldberg.nat_const,
  ``VerificationMaster.Goldberg.NaturalAt.succ,
  ``VerificationMaster.Goldberg.ContinuousAt.column,
  ``VerificationMaster.Goldberg.read_digit,
  ``VerificationMaster.Goldberg.grid_exists,
  ``VerificationMaster.Goldberg.Grid.cell,
  ``VerificationMaster.Goldberg.Grid.decode,
  ``VerificationMaster.Goldberg.Grid.high,
  ``VerificationMaster.Goldberg.firstSup_below,
  ``VerificationMaster.Goldberg.common_bound,
  ``VerificationMaster.Goldberg.Joined.realizes,
  ``VerificationMaster.Goldberg.Joined.extends_piece,
  ``VerificationMaster.Goldberg.Joined.tuple,
  ``VerificationMaster.Goldberg.Joined.origins,
  ``VerificationMaster.Goldberg.terrain_old,
  ``VerificationMaster.Goldberg.dataSet_old,
  ``VerificationMaster.Goldberg.least_reading_fn,
  ``VerificationMaster.Goldberg.Growing.covers,
  ``VerificationMaster.Goldberg.Growing.observed_at,
  ``VerificationMaster.Goldberg.Growing.read,
  ``VerificationMaster.Goldberg.single_image,
  ``VerificationMaster.Goldberg.commonreal,
  ``VerificationMaster.Goldberg.named_doublets,
  ``VerificationMaster.Goldberg.FullBook.sample_closed,
  ``VerificationMaster.Goldberg.FullBook.examine_sample,
  ``VerificationMaster.Goldberg.composed_expression,
  ``VerificationMaster.Goldberg.combined_iff,
  ``VerificationMaster.Goldberg.conservation,
  ``VerificationMaster.Goldberg.gap,
  ``VerificationMaster.Goldberg.gaps_in,
  ``VerificationMaster.Goldberg.reflects,
  ``VerificationMaster.Goldberg.total,
  ``VerificationMaster.Goldberg.compose,
  ``VerificationMaster.Goldberg.Report.approach,
  ``VerificationMaster.Goldberg.takes_of_markedCopies,
  ``VerificationMaster.Goldberg.Takes.consistent,
  ``VerificationMaster.Goldberg.ConsistentEntry.piece,
  ``VerificationMaster.Goldberg.Takes.between,
  ``VerificationMaster.Goldberg.hull_derived,
  ``VerificationMaster.Goldberg.list_tables,
  ``VerificationMaster.Goldberg.divide,
  ``VerificationMaster.Goldberg.number_in,
  ``VerificationMaster.Goldberg.number_fn,
  ``VerificationMaster.Goldberg.piecewise_number,
  ``VerificationMaster.Goldberg.NaturalAt.smaller,
  ``VerificationMaster.Goldberg.countable,
  ``VerificationMaster.Goldberg.first_long,
  ``VerificationMaster.Goldberg.FirstLong.unique,
  ``VerificationMaster.Goldberg.countable_segment,
  ``VerificationMaster.Goldberg.below_frontier,
  ``VerificationMaster.Goldberg.countable_indices,
  ``VerificationMaster.Goldberg.hasParts_code,
  ``VerificationMaster.Goldberg.hasParts_zf,
  ``VerificationMaster.Goldberg.Window.parts,
  ``VerificationMaster.Goldberg.productSet_code,
  ``VerificationMaster.Goldberg.productSet_iff,
  ``VerificationMaster.Goldberg.available_of_selector,
  ``VerificationMaster.Goldberg.available_of_suslin,
  ``VerificationMaster.Goldberg.available_relative,
  ``VerificationMaster.Goldberg.defeat_project,
  ``VerificationMaster.Goldberg.available_of_decoder,
  ``VerificationMaster.Goldberg.decoder_relative,
  ``VerificationMaster.Goldberg.edges_cross,
  ``VerificationMaster.Goldberg.rank_eq,
  ``VerificationMaster.Goldberg.layer_graph,
  ``VerificationMaster.Goldberg.decoder_first,
  ``VerificationMaster.Goldberg.decoder_layers,
  ``VerificationMaster.Goldberg.defeat,
  ``VerificationMaster.Goldberg.internal_defeat,
  ``VerificationMaster.Goldberg.prev_index,
  ``VerificationMaster.Goldberg.prepend_walk,
  ``VerificationMaster.Goldberg.denseSlot_fn,
  ``VerificationMaster.Goldberg.dense_fits,
  ``VerificationMaster.Goldberg.Desk.adjoin,
  ``VerificationMaster.Goldberg.Desk.range,
  ``VerificationMaster.Goldberg.Desk.tuple,
  ``VerificationMaster.Goldberg.Desk.frame,
  ``VerificationMaster.Goldberg.Reading.unique,
  ``VerificationMaster.Goldberg.Reading.transfers,
  ``VerificationMaster.Goldberg.wrong_bit,
  ``VerificationMaster.Goldberg.unequal,
  ``VerificationMaster.Goldberg.Cross.pull,
  ``VerificationMaster.Goldberg.ContinuousAt.col_k,
  ``VerificationMaster.Goldberg.ContinuousAt.kid,
  ``VerificationMaster.Goldberg.CoveredLevels.any,
  ``VerificationMaster.Goldberg.CoveredLevels.ledger,
  ``VerificationMaster.Goldberg.CoveredLevels.rest,
  ``VerificationMaster.Goldberg.CoveredLevels.chronicle,
  ``VerificationMaster.Goldberg.pack_edge,
  ``VerificationMaster.Goldberg.front_scan,
  ``VerificationMaster.Goldberg.row_fn,
  ``VerificationMaster.Goldberg.markBits_fn,
  ``VerificationMaster.Goldberg.stamp_fn,
  ``VerificationMaster.Goldberg.erase_fn,
  ``VerificationMaster.Goldberg.drift,
  ``VerificationMaster.Goldberg.CoveredOrigins.levels,
  ``VerificationMaster.Goldberg.CoveredOrigins.locate,
  ``VerificationMaster.Goldberg.CoveredOrigins.graph,
  ``VerificationMaster.Goldberg.CoveredOrigins.bare,
  ``VerificationMaster.Goldberg.CoveredOrigins.origin,
  ``VerificationMaster.Goldberg.relations,
  ``VerificationMaster.Goldberg.run_pred,
  ``VerificationMaster.Goldberg.replies,
  ``VerificationMaster.Goldberg.Realizes.maps,
  ``VerificationMaster.Goldberg.Desk.writes_rel,
  ``VerificationMaster.Goldberg.index_zf,
  ``VerificationMaster.Goldberg.index_hc,
  ``VerificationMaster.Goldberg.Origin.frame_in,
  ``VerificationMaster.Goldberg.Origin.writes_iff,
  ``VerificationMaster.Goldberg.envelope,
  ``VerificationMaster.Goldberg.marked,
  ``VerificationMaster.Goldberg.erasure,
  ``VerificationMaster.Goldberg.playing,
  ``VerificationMaster.Goldberg.mixed_game,
  ``VerificationMaster.Goldberg.examine_sound,
  ``VerificationMaster.Goldberg.moves_sound,
  ``VerificationMaster.Goldberg.defined_iff,
  ``VerificationMaster.Goldberg.defined_unique,
  ``VerificationMaster.Goldberg.by_code,
  ``VerificationMaster.Goldberg.Passage.defined,
  ``VerificationMaster.Goldberg.Passage.defines,
  ``VerificationMaster.Goldberg.Origin.anchor_line,
  ``VerificationMaster.Goldberg.line_satisfies,
  ``VerificationMaster.Goldberg.Origin.speaks,
  ``VerificationMaster.Goldberg.advance_fn,
  ``VerificationMaster.Goldberg.advance_agree,
  ``VerificationMaster.Goldberg.first_reply,
  ``VerificationMaster.Goldberg.advance_typed,
  ``VerificationMaster.Goldberg.constant_at,
  ``VerificationMaster.Goldberg.DecideOn.choose,
  ``VerificationMaster.Goldberg.repair_test,
  ``VerificationMaster.Goldberg.repaired_test,
  ``VerificationMaster.Goldberg.faults,
  ``VerificationMaster.Goldberg.fails_iff,
  ``VerificationMaster.Goldberg.fiber_at,
  ``VerificationMaster.Goldberg.fiber_closed,
  ``VerificationMaster.Goldberg.chosen_fn,
  ``VerificationMaster.Goldberg.chosen_at,
  ``VerificationMaster.Goldberg.limit_old,
  ``VerificationMaster.Goldberg.limit_ord,
  ``VerificationMaster.Goldberg.in_limit,
  ``VerificationMaster.Goldberg.aleph_base,
  ``VerificationMaster.Goldberg.below_limit,
  ``VerificationMaster.Goldberg.tuple_bind,
  ``VerificationMaster.Goldberg.TableHome.finite,
  ``VerificationMaster.Goldberg.TableHome.functions,
  ``VerificationMaster.Goldberg.TableHome.ascend,
  ``VerificationMaster.Goldberg.hasHome_code,
  ``VerificationMaster.Goldberg.hasHome_zf,
  ``VerificationMaster.Goldberg.hasHome.home,
  ``VerificationMaster.Goldberg.indexedBy_code,
  ``VerificationMaster.Goldberg.Grid.encodes,
  ``VerificationMaster.Goldberg.Grid.uniqueLabel,
  ``VerificationMaster.Goldberg.stop_reached,
  ``VerificationMaster.Goldberg.reached_step,
  ``VerificationMaster.Goldberg.reached_old,
  ``VerificationMaster.Goldberg.finite_disjunction,
  ``VerificationMaster.Goldberg.finite_expression,
  ``VerificationMaster.Goldberg.range_def,
  ``VerificationMaster.Goldberg.twos_in_stage,
  ``VerificationMaster.Goldberg.hc_old,
  ``VerificationMaster.Goldberg.hc_func,
  ``VerificationMaster.Goldberg.hc_functions,
  ``VerificationMaster.Goldberg.hc_of_table,
  ``VerificationMaster.Goldberg.table_down,
  ``VerificationMaster.Goldberg.table_up,
  ``VerificationMaster.Goldberg.first_base,
  ``VerificationMaster.Goldberg.from_first_fits,
  ``VerificationMaster.Goldberg.entry_code,
  ``VerificationMaster.Goldberg.first_code,
  ``VerificationMaster.Goldberg.check_origin_code,
  ``VerificationMaster.Goldberg.check_origin_iff,
  ``VerificationMaster.Goldberg.firstCode_rel,
  ``VerificationMaster.Goldberg.firstCode_iff,
  ``VerificationMaster.Goldberg.firstCode_at,
  ``VerificationMaster.Goldberg.appears_rel,
  ``VerificationMaster.Goldberg.appears_iff,
  ``VerificationMaster.Goldberg.rank_lower,
  ``VerificationMaster.Goldberg.rank_length,
  ``VerificationMaster.Goldberg.rank_projects,
  ``VerificationMaster.Goldberg.first_presentation,
  ``VerificationMaster.Goldberg.early_reflection,
  ``VerificationMaster.Goldberg.omega_before,
  ``VerificationMaster.Goldberg.Origin.ranked_scores,
  ``VerificationMaster.Goldberg.first_ranked,
  ``VerificationMaster.Goldberg.first_bounded,
  ``VerificationMaster.Goldberg.first_segment,
  ``VerificationMaster.Goldberg.firstSup_old,
  ``VerificationMaster.Goldberg.firstSup_mem,
  ``VerificationMaster.Goldberg.firstSup_ord,
  ``VerificationMaster.Goldberg.resultAt_fn,
  ``VerificationMaster.Goldberg.resultAt_onto,
  ``VerificationMaster.Goldberg.CollectionOf.unique,
  ``VerificationMaster.Goldberg.fuse,
  ``VerificationMaster.Goldberg.first_witness,
  ``VerificationMaster.Goldberg.batch_codes,
  ``VerificationMaster.Goldberg.first_lists,
  ``VerificationMaster.Goldberg.first_fits,
  ``VerificationMaster.Goldberg.Passage.real_back,
  ``VerificationMaster.Goldberg.Passage.hit_omega,
  ``VerificationMaster.Goldberg.Passage.reflect_real,
  ``VerificationMaster.Goldberg.Passage.reflect_name,
  ``VerificationMaster.Goldberg.Passage.omega,
  ``VerificationMaster.Goldberg.Passage.natural,
  ``VerificationMaster.Goldberg.Passage.real,
  ``VerificationMaster.Goldberg.Reading.flag,
  ``VerificationMaster.Goldberg.Reading.table,
  ``VerificationMaster.Goldberg.index_delay,
  ``VerificationMaster.Goldberg.fork_mono,
  ``VerificationMaster.Goldberg.fork_agree,
  ``VerificationMaster.Goldberg.fork_fn,
  ``VerificationMaster.Goldberg.fork_valid,
  ``VerificationMaster.Goldberg.fork_lip,
  ``VerificationMaster.Goldberg.snapshot_fn,
  ``VerificationMaster.Goldberg.frame_fn,
  ``VerificationMaster.Goldberg.snapshot_real,
  ``VerificationMaster.Goldberg.snapshot_at,
  ``VerificationMaster.Goldberg.snapshot_inj,
  ``VerificationMaster.Goldberg.recover,
  ``VerificationMaster.Goldberg.first_unranked,
  ``VerificationMaster.Goldberg.LimitBase.hart_below,
  ``VerificationMaster.Goldberg.LimitBase.initial,
  ``VerificationMaster.Goldberg.LimitBase.uncountable_cofinality,
  ``VerificationMaster.Goldberg.decoder_directs,
  ``VerificationMaster.Goldberg.actualParts_code,
  ``VerificationMaster.Goldberg.actualParts_zf,
  ``VerificationMaster.Goldberg.Window.parts_eq,
  ``VerificationMaster.Goldberg.Reading.congr,
  ``VerificationMaster.Goldberg.Joined.book,
  ``VerificationMaster.Goldberg.duel_pred,
  ``VerificationMaster.Goldberg.against_infinite,
  ``VerificationMaster.Goldberg.game_order,
  ``VerificationMaster.Goldberg.game_le,
  ``VerificationMaster.Goldberg.named_from_two,
  ``VerificationMaster.Goldberg.named_pair,
  ``VerificationMaster.Goldberg.named_two,
  ``VerificationMaster.Goldberg.named_subset,
  ``VerificationMaster.Goldberg.named_level,
  ``VerificationMaster.Goldberg.Gloss.points,
  ``VerificationMaster.Goldberg.Gloss.coincide,
  ``VerificationMaster.Goldberg.Gloss.faithful,
  ``VerificationMaster.Goldberg.Gloss.member,
  ``VerificationMaster.Goldberg.Gloss.semantics,
  ``VerificationMaster.Goldberg.Gloss.bridge,
  ``VerificationMaster.Goldberg.Assembled.enlarge,
  ``VerificationMaster.Goldberg.Growing.twin,
  ``VerificationMaster.Goldberg.Growing.glue,
  ``VerificationMaster.Goldberg.draw_fn,
  ``VerificationMaster.Goldberg.lex_unique,
  ``VerificationMaster.Goldberg.grid_cover,
  ``VerificationMaster.Goldberg.display,
  ``VerificationMaster.Goldberg.ht_ex,
  ``VerificationMaster.Goldberg.ht_all,
  ``VerificationMaster.Goldberg.ht_by_mem,
  ``VerificationMaster.Goldberg.ht_two,
  ``VerificationMaster.Goldberg.ht_pair,
  ``VerificationMaster.Goldberg.ht_union,
  ``VerificationMaster.Goldberg.hc_definition,
  ``VerificationMaster.Goldberg.hc_express,
  ``VerificationMaster.Goldberg.ht_defines,
  ``VerificationMaster.Goldberg.ht_ev,
  ``VerificationMaster.Goldberg.ht_left,
  ``VerificationMaster.Goldberg.ht_right,
  ``VerificationMaster.Goldberg.ht_product,
  ``VerificationMaster.Goldberg.ht_roster,
  ``VerificationMaster.Goldberg.stitch_digits,
  ``VerificationMaster.Goldberg.ht_stitch,
  ``VerificationMaster.Goldberg.ht_closed,
  ``VerificationMaster.Goldberg.validList_iff,
  ``VerificationMaster.Goldberg.ht_body,
  ``VerificationMaster.Goldberg.ht_index,
  ``VerificationMaster.Goldberg.ht_col,
  ``VerificationMaster.Goldberg.ht_copies,
  ``VerificationMaster.Goldberg.ht_preserves,
  ``VerificationMaster.Goldberg.ambient_rel,
  ``VerificationMaster.Goldberg.ht_sep,
  ``VerificationMaster.Goldberg.unpack_input,
  ``VerificationMaster.Goldberg.hc_trial,
  ``VerificationMaster.Goldberg.empty_lt_hart,
  ``VerificationMaster.Goldberg.zero_length,
  ``VerificationMaster.Goldberg.realize_length,
  ``VerificationMaster.Goldberg.hart_cover,
  ``VerificationMaster.Goldberg.fenced_code,
  ``VerificationMaster.Goldberg.fenced_zf,
  ``VerificationMaster.Goldberg.Window.no_emb,
  ``VerificationMaster.Goldberg.bounded_hart,
  ``VerificationMaster.Goldberg.hc_term,
  ``VerificationMaster.Goldberg.hc_unions,
  ``VerificationMaster.Goldberg.hc_table,
  ``VerificationMaster.Goldberg.test_zf,
  ``VerificationMaster.Goldberg.test_hc,
  ``VerificationMaster.Goldberg.shape_code,
  ``VerificationMaster.Goldberg.shape_iff,
  ``VerificationMaster.Goldberg.recipe_code,
  ``VerificationMaster.Goldberg.recipe_iff,
  ``VerificationMaster.Goldberg.localHit_code,
  ``VerificationMaster.Goldberg.Window.localHit_iff,
  ``VerificationMaster.Goldberg.recognized_code,
  ``VerificationMaster.Goldberg.Window.recognized_iff,
  ``VerificationMaster.Goldberg.same_bit,
  ``VerificationMaster.Goldberg.hull_table,
  ``VerificationMaster.Goldberg.marker_code,
  ``VerificationMaster.Goldberg.Desk.detected_iff,
  ``VerificationMaster.Goldberg.Desk.structured,
  ``VerificationMaster.Goldberg.Desk.detects,
  ``VerificationMaster.Goldberg.NamesOne.identical,
  ``VerificationMaster.Goldberg.alone_iff,
  ``VerificationMaster.Goldberg.Passage.preserves_name,
  ``VerificationMaster.Goldberg.InputAt.shift,
  ``VerificationMaster.Goldberg.InputAt.in_hc,
  ``VerificationMaster.Goldberg.InputAt.coded,
  ``VerificationMaster.Goldberg.InputAt.binary,
  ``VerificationMaster.Goldberg.inscribed_code,
  ``VerificationMaster.Goldberg.Window.inscribed_iff,
  ``VerificationMaster.Goldberg.pinnedArgs_code,
  ``VerificationMaster.Goldberg.Grid.address_rel,
  ``VerificationMaster.Goldberg.Grid.index_fn,
  ``VerificationMaster.Goldberg.Grid.listing,
  ``VerificationMaster.Goldberg.marked_code,
  ``VerificationMaster.Goldberg.marked_iff_named,
  ``VerificationMaster.Goldberg.namable_old,
  ``VerificationMaster.Goldberg.Accessible.truth,
  ``VerificationMaster.Goldberg.hereditary_image,
  ``VerificationMaster.Goldberg.hereditary_truth,
  ``VerificationMaster.Goldberg.Desk.accepts_rel,
  ``VerificationMaster.Goldberg.Desk.accepts_zf,
  ``VerificationMaster.Goldberg.Desk.interpret,
  ``VerificationMaster.Goldberg.append_term,
  ``VerificationMaster.Goldberg.readsName_rel,
  ``VerificationMaster.Goldberg.tupleOf_rel,
  ``VerificationMaster.Goldberg.viaKey_rel,
  ``VerificationMaster.Goldberg.ordinalRank_fn,
  ``VerificationMaster.Goldberg.levels_filled,
  ``VerificationMaster.Goldberg.FullBook.rank_small,
  ``VerificationMaster.Goldberg.FullBook.weights,
  ``VerificationMaster.Goldberg.proper_with_labels,
  ``VerificationMaster.Goldberg.record_exists,
  ``VerificationMaster.Goldberg.script_last,
  ``VerificationMaster.Goldberg.readsName_iff,
  ``VerificationMaster.Goldberg.Window.secondLaw_iff,
  ``VerificationMaster.Goldberg.adjoinLaw_iff,
  ``VerificationMaster.Goldberg.first_pred,
  ``VerificationMaster.Goldberg.remove_extra,
  ``VerificationMaster.Goldberg.stamped_iff,
  ``VerificationMaster.Goldberg.stamped_old,
  ``VerificationMaster.Goldberg.bottom_test,
  ``VerificationMaster.Goldberg.proper_test,
  ``VerificationMaster.Goldberg.down_witness,
  ``VerificationMaster.Goldberg.type_fn,
  ``VerificationMaster.Goldberg.has_chart,
  ``VerificationMaster.Goldberg.chart_eq,
  ``VerificationMaster.Goldberg.length_exact,
  ``VerificationMaster.Goldberg.length_nonempty,
  ``VerificationMaster.Goldberg.void_type,
  ``VerificationMaster.Goldberg.lex_order,
  ``VerificationMaster.Goldberg.lex_lt,
  ``VerificationMaster.Goldberg.score_term,
  ``VerificationMaster.Goldberg.number_fun,
  ``VerificationMaster.Goldberg.lex_old,
  ``VerificationMaster.Goldberg.lex_step,
  ``VerificationMaster.Goldberg.both_coords,
  ``VerificationMaster.Goldberg.lex_total,
  ``VerificationMaster.Goldberg.lex_trans,
  ``VerificationMaster.Goldberg.lex_ordered,
  ``VerificationMaster.Goldberg.line_edge,
  ``VerificationMaster.Goldberg.line_fn,
  ``VerificationMaster.Goldberg.earlier_trans,
  ``VerificationMaster.Goldberg.earlier_split,
  ``VerificationMaster.Goldberg.earlier_left,
  ``VerificationMaster.Goldberg.earlier_right,
  ``VerificationMaster.Goldberg.cut_answer,
  ``VerificationMaster.Goldberg.next_safe,
  ``VerificationMaster.Goldberg.graph_at,
  ``VerificationMaster.Goldberg.graph_lip,
  ``VerificationMaster.Goldberg.graph_delay,
  ``VerificationMaster.Goldberg.dichotomy,
  ``VerificationMaster.Goldberg.list_fn,
  ``VerificationMaster.Goldberg.list_small,
  ``VerificationMaster.Goldberg.join_three,
  ``VerificationMaster.Goldberg.list_onto,
  ``VerificationMaster.Goldberg.DecideOn.equiv,
  ``VerificationMaster.Goldberg.Accessible.subnatural,
  ``VerificationMaster.Goldberg.Accessible.literal,
  ``VerificationMaster.Goldberg.localWord_code,
  ``VerificationMaster.Goldberg.Window.word,
  ``VerificationMaster.Goldberg.localDoc_code,
  ``VerificationMaster.Goldberg.Window.doc,
  ``VerificationMaster.Goldberg.listsFrame_code,
  ``VerificationMaster.Goldberg.localName_code,
  ``VerificationMaster.Goldberg.Over.minute,
  ``VerificationMaster.Goldberg.Over.read,
  ``VerificationMaster.Goldberg.Over.test,
  ``VerificationMaster.Goldberg.Over.entry,
  ``VerificationMaster.Goldberg.Over.realize,
  ``VerificationMaster.Goldberg.DecideOn.iff,
  ``VerificationMaster.Goldberg.DecideOn.neg,
  ``VerificationMaster.Goldberg.DecideOn.and,
  ``VerificationMaster.Goldberg.DecideOn.or,
  ``VerificationMaster.Goldberg.DecideOn.imp,
  ``VerificationMaster.Goldberg.decide_eq,
  ``VerificationMaster.Goldberg.decide_some,
  ``VerificationMaster.Goldberg.decide_all,
  ``VerificationMaster.Goldberg.num_some,
  ``VerificationMaster.Goldberg.num_all,
  ``VerificationMaster.Goldberg.line_expr,
  ``VerificationMaster.Goldberg.line_iff,
  ``VerificationMaster.Goldberg.markReal,
  ``VerificationMaster.Goldberg.Takes.mark,
  ``VerificationMaster.Goldberg.nonzero_index,
  ``VerificationMaster.Goldberg.constant_real,
  ``VerificationMaster.Goldberg.zero_index,
  ``VerificationMaster.Goldberg.first_steady,
  ``VerificationMaster.Goldberg.index_nat,
  ``VerificationMaster.Goldberg.down_sound,
  ``VerificationMaster.Goldberg.less_height,
  ``VerificationMaster.Goldberg.embeds_test,
  ``VerificationMaster.Goldberg.height_test,
  ``VerificationMaster.Goldberg.Joined.actual_param,
  ``VerificationMaster.Goldberg.Joined.actual_seed,
  ``VerificationMaster.Goldberg.Joined.reading,
  ``VerificationMaster.Goldberg.mixed_truth,
  ``VerificationMaster.Goldberg.mixed_predicate,
  ``VerificationMaster.Goldberg.hc_project,
  ``VerificationMaster.Goldberg.tapeFields_tape,
  ``VerificationMaster.Goldberg.tapeFields_cont,
  ``VerificationMaster.Goldberg.hc_game,
  ``VerificationMaster.Goldberg.hasBoard_code,
  ``VerificationMaster.Goldberg.board_zf,
  ``VerificationMaster.Goldberg.Window.position_eq,
  ``VerificationMaster.Goldberg.Window.strategy_in,
  ``VerificationMaster.Goldberg.Window.play_in,
  ``VerificationMaster.Goldberg.moveAddress_iff,
  ``VerificationMaster.Goldberg.move_unique,
  ``VerificationMaster.Goldberg.moveNumber_fn,
  ``VerificationMaster.Goldberg.move_number,
  ``VerificationMaster.Goldberg.play_box_small,
  ``VerificationMaster.Goldberg.playsFor_code,
  ``VerificationMaster.Goldberg.restricted_position,
  ``VerificationMaster.Goldberg.restricted_exact,
  ``VerificationMaster.Goldberg.Window.plays_iff,
  ``VerificationMaster.Goldberg.atRound_code,
  ``VerificationMaster.Goldberg.Window.round,
  ``VerificationMaster.Goldberg.Window.turn_iff,
  ``VerificationMaster.Goldberg.digitSide_code,
  ``VerificationMaster.Goldberg.Window.side_iff,
  ``VerificationMaster.Goldberg.write_fn,
  ``VerificationMaster.Goldberg.write_eq,
  ``VerificationMaster.Goldberg.old,
  ``VerificationMaster.Goldberg.graph_iff,
  ``VerificationMaster.Goldberg.results,
  ``VerificationMaster.Goldberg.addressFor_code,
  ``VerificationMaster.Goldberg.Grid.at_most_one,
  ``VerificationMaster.Goldberg.Grid.locate,
  ``VerificationMaster.Goldberg.stack_in,
  ``VerificationMaster.Goldberg.fetch_code,
  ``VerificationMaster.Goldberg.fetch_iff,
  ``VerificationMaster.Goldberg.fetch_marked,
  ``VerificationMaster.Goldberg.codec_old,
  ``VerificationMaster.Goldberg.hull_eval,
  ``VerificationMaster.Goldberg.hull_preimage,
  ``VerificationMaster.Goldberg.hull_closed_names,
  ``VerificationMaster.Goldberg.Origin.condense,
  ``VerificationMaster.Goldberg.Passage.fix_named,
  ``VerificationMaster.Goldberg.Origin.named_old,
  ``VerificationMaster.Goldberg.Origin.all_named,
  ``VerificationMaster.Goldberg.Origin.supply_fixed,
  ``VerificationMaster.Goldberg.Origin.via,
  ``VerificationMaster.Goldberg.named_mono,
  ``VerificationMaster.Goldberg.namable_iff,
  ``VerificationMaster.Goldberg.named_hull,
  ``VerificationMaster.Goldberg.Supplies.tuple,
  ``VerificationMaster.Goldberg.decodeName_fn,
  ``VerificationMaster.Goldberg.decodeNamed,
  ``VerificationMaster.Goldberg.named_base,
  ``VerificationMaster.Goldberg.named_lift,
  ``VerificationMaster.Goldberg.named_and,
  ``VerificationMaster.Goldberg.named_neg,
  ``VerificationMaster.Goldberg.named_ex,
  ``VerificationMaster.Goldberg.named_formula,
  ``VerificationMaster.Goldberg.named_pins,
  ``VerificationMaster.Goldberg.named_instance,
  ``VerificationMaster.Goldberg.infinite_walk,
  ``VerificationMaster.Goldberg.no_path,
  ``VerificationMaster.Goldberg.point_marker,
  ``VerificationMaster.Goldberg.some_number,
  ``VerificationMaster.Goldberg.all_numbers,
  ``VerificationMaster.Goldberg.box_typed,
  ``VerificationMaster.Goldberg.box_name,
  ``VerificationMaster.Goldberg.names_cover,
  ``VerificationMaster.Goldberg.box_order,
  ``VerificationMaster.Goldberg.width_nat,
  ``VerificationMaster.Goldberg.view_real,
  ``VerificationMaster.Goldberg.tune,
  ``VerificationMaster.Goldberg.gaps_fn,
  ``VerificationMaster.Goldberg.notes_fn,
  ``VerificationMaster.Goldberg.port_test,
  ``VerificationMaster.Goldberg.observed_set,
  ``VerificationMaster.Goldberg.ReadingLaws.left,
  ``VerificationMaster.Goldberg.ReadingLaws.right,
  ``VerificationMaster.Goldberg.ReadingLaws.complete,
  ``VerificationMaster.Goldberg.formula_expression,
  ``VerificationMaster.Goldberg.finite_conjunction,
  ``VerificationMaster.Goldberg.open_tuple,
  ``VerificationMaster.Goldberg.eq_rep,
  ``VerificationMaster.Goldberg.ContinuousAt.linked,
  ``VerificationMaster.Goldberg.answers,
  ``VerificationMaster.Goldberg.score_fn,
  ``VerificationMaster.Goldberg.Order.mark,
  ``VerificationMaster.Goldberg.Order.lower,
  ``VerificationMaster.Goldberg.Order.prior,
  ``VerificationMaster.Goldberg.Order.le,
  ``VerificationMaster.Goldberg.Order.exact_lt,
  ``VerificationMaster.Goldberg.Order.ordinal,
  ``VerificationMaster.Goldberg.bottom_iff,
  ``VerificationMaster.Goldberg.chartBound_code,
  ``VerificationMaster.Goldberg.chartBound_zf,
  ``VerificationMaster.Goldberg.Window.chart_bound,
  ``VerificationMaster.Goldberg.order_of_proper,
  ``VerificationMaster.Goldberg.proper_of_values,
  ``VerificationMaster.Goldberg.Order.old,
  ``VerificationMaster.Goldberg.Order.value,
  ``VerificationMaster.Goldberg.Order.bound_length,
  ``VerificationMaster.Goldberg.Order.score_unique,
  ``VerificationMaster.Goldberg.Origin.cover_scores,
  ``VerificationMaster.Goldberg.pointAt_code,
  ``VerificationMaster.Goldberg.Window.point_iff,
  ``VerificationMaster.Goldberg.Window.col,
  ``VerificationMaster.Goldberg.Origin.top,
  ``VerificationMaster.Goldberg.Origin.first,
  ``VerificationMaster.Goldberg.Origin.identical,
  ``VerificationMaster.Goldberg.Passage.rooted,
  ``VerificationMaster.Goldberg.Over.enters,
  ``VerificationMaster.Goldberg.Origin.cover,
  ``VerificationMaster.Goldberg.Origin.small,
  ``VerificationMaster.Goldberg.cantor_transitive,
  ``VerificationMaster.Goldberg.Origin.below,
  ``VerificationMaster.Goldberg.Passage.origin_down,
  ``VerificationMaster.Goldberg.Origin.stage_values,
  ``VerificationMaster.Goldberg.Origin.augmented_names,
  ``VerificationMaster.Goldberg.Origin.name_hull,
  ``VerificationMaster.Goldberg.parameterCode.carry,
  ``VerificationMaster.Goldberg.parameter_reflection,
  ``VerificationMaster.Goldberg.first_step,
  ``VerificationMaster.Goldberg.arg_cont,
  ``VerificationMaster.Goldberg.param_cont,
  ``VerificationMaster.Goldberg.extend_pos,
  ``VerificationMaster.Goldberg.ContinuousAt.shift,
  ``VerificationMaster.Goldberg.Positive.split,
  ``VerificationMaster.Goldberg.bind,
  ``VerificationMaster.Goldberg.some_real,
  ``VerificationMaster.Goldberg.all_real,
  ``VerificationMaster.Goldberg.bit_nat,
  ``VerificationMaster.Goldberg.follow_at,
  ``VerificationMaster.Goldberg.path_unique,
  ``VerificationMaster.Goldberg.walk_pred,
  ``VerificationMaster.Goldberg.miss_pred,
  ``VerificationMaster.Goldberg.Between.compat,
  ``VerificationMaster.Goldberg.Lineage.through,
  ``VerificationMaster.Goldberg.Lineage.on_path,
  ``VerificationMaster.Goldberg.parallel_regions,
  ``VerificationMaster.Goldberg.script_pred,
  ``VerificationMaster.Goldberg.connect,
  ``VerificationMaster.Goldberg.FullBook.cofinal,
  ``VerificationMaster.Goldberg.FullBook.plays,
  ``VerificationMaster.Goldberg.pulled_old,
  ``VerificationMaster.Goldberg.pulled_onto,
  ``VerificationMaster.Goldberg.erase_mem,
  ``VerificationMaster.Goldberg.pulls,
  ``VerificationMaster.Goldberg.samples,
  ``VerificationMaster.Goldberg.priority_code,
  ``VerificationMaster.Goldberg.Window.precedes,
  ``VerificationMaster.Goldberg.priority_iff,
  ``VerificationMaster.Goldberg.lead_code,
  ``VerificationMaster.Goldberg.precedes_tree,
  ``VerificationMaster.Goldberg.record_earlier,
  ``VerificationMaster.Goldberg.ticket_order,
  ``VerificationMaster.Goldberg.desk_tm,
  ``VerificationMaster.Goldberg.desk_old,
  ``VerificationMaster.Goldberg.pay_at,
  ``VerificationMaster.Goldberg.rating,
  ``VerificationMaster.Goldberg.primitives_code,
  ``VerificationMaster.Goldberg.instruction_code,
  ``VerificationMaster.Goldberg.scripted_code,
  ``VerificationMaster.Goldberg.documents_code,
  ``VerificationMaster.Goldberg.Window.documents_iff,
  ``VerificationMaster.Goldberg.lip_comp,
  ``VerificationMaster.Goldberg.progress,
  ``VerificationMaster.Goldberg.raise_labels,
  ``VerificationMaster.Goldberg.natural_bound,
  ``VerificationMaster.Goldberg.Project.bound,
  ``VerificationMaster.Goldberg.common_labels,
  ``VerificationMaster.Goldberg.Project.iff,
  ``VerificationMaster.Goldberg.Positive.iff,
  ``VerificationMaster.Goldberg.Positive.or,
  ``VerificationMaster.Goldberg.Project.exists_real,
  ``VerificationMaster.Goldberg.Project.all_real,
  ``VerificationMaster.Goldberg.top,
  ``VerificationMaster.Goldberg.column_code,
  ``VerificationMaster.Goldberg.column_iff,
  ``VerificationMaster.Goldberg.unpacks,
  ``VerificationMaster.Goldberg.data_mem,
  ``VerificationMaster.Goldberg.data_prefix,
  ``VerificationMaster.Goldberg.clusters_lim,
  ``VerificationMaster.Goldberg.next_bound,
  ``VerificationMaster.Goldberg.forall_cover,
  ``VerificationMaster.Goldberg.exists_cover,
  ``VerificationMaster.Goldberg.triple_law,
  ``VerificationMaster.Goldberg.law_test,
  ``VerificationMaster.Goldberg.dual_pred,
  ``VerificationMaster.Goldberg.support_pred,
  ``VerificationMaster.Goldberg.numeral_exp,
  ``VerificationMaster.Goldberg.rawHit_iff,
  ``VerificationMaster.Goldberg.rawPair_iff,
  ``VerificationMaster.Goldberg.rawEval_iff,
  ``VerificationMaster.Goldberg.rawEval_code,
  ``VerificationMaster.Goldberg.five_code,
  ``VerificationMaster.Goldberg.Window.five_iff,
  ``VerificationMaster.Goldberg.Over.realize_subset,
  ``VerificationMaster.Goldberg.CoveredLevels.pair,
  ``VerificationMaster.Goldberg.read_route,
  ``VerificationMaster.Goldberg.decoder_onto,
  ``VerificationMaster.Goldberg.Passage.read_down,
  ``VerificationMaster.Goldberg.ReadingLaws.onto,
  ``VerificationMaster.Goldberg.ReadingLaws.sub,
  ``VerificationMaster.Goldberg.facts_old,
  ``VerificationMaster.Goldberg.facts_iff,
  ``VerificationMaster.Goldberg.Origin.full_book,
  ``VerificationMaster.Goldberg.real_book,
  ``VerificationMaster.Goldberg.Window.fetch_args,
  ``VerificationMaster.Goldberg.pin_arguments,
  ``VerificationMaster.Goldberg.Early.bound_args,
  ``VerificationMaster.Goldberg.boundedArgs.pinned,
  ``VerificationMaster.Goldberg.query_fn,
  ``VerificationMaster.Goldberg.query_old,
  ``VerificationMaster.Goldberg.query_func,
  ``VerificationMaster.Goldberg.query_onto,
  ``VerificationMaster.Goldberg.listHas_code,
  ``VerificationMaster.Goldberg.Window.onCol,
  ``VerificationMaster.Goldberg.Window.listHas_iff,
  ``VerificationMaster.Goldberg.Origin.indicated,
  ``VerificationMaster.Goldberg.Origin.global_reading,
  ``VerificationMaster.Goldberg.mark_of_good,
  ``VerificationMaster.Goldberg.interpret,
  ``VerificationMaster.Goldberg.Assembled.interpreted,
  ``VerificationMaster.Goldberg.current_entry,
  ``VerificationMaster.Goldberg.records_grow,
  ``VerificationMaster.Goldberg.records_cover,
  ``VerificationMaster.Goldberg.IndexBook.blank,
  ``VerificationMaster.Goldberg.IndexBook.desk,
  ``VerificationMaster.Goldberg.IndexBook.decoder,
  ``VerificationMaster.Goldberg.IndexBook.onto,
  ``VerificationMaster.Goldberg.Succeeds.start,
  ``VerificationMaster.Goldberg.reflects_first,
  ``VerificationMaster.Goldberg.testVector,
  ``VerificationMaster.Goldberg.checkTest_code,
  ``VerificationMaster.Goldberg.first_reflect,
  ``VerificationMaster.Goldberg.first_small,
  ``VerificationMaster.Goldberg.first_thin,
  ``VerificationMaster.Goldberg.Window.reply_iff,
  ``VerificationMaster.Goldberg.comesBefore_iff,
  ``VerificationMaster.Goldberg.secondLaw_code,
  ``VerificationMaster.Goldberg.remaining,
  ``VerificationMaster.Goldberg.residual,
  ``VerificationMaster.Goldberg.Project.restrict,
  ``VerificationMaster.Goldberg.identity_real,
  ``VerificationMaster.Goldberg.Positive.and,
  ``VerificationMaster.Goldberg.On.iff,
  ``VerificationMaster.Goldberg.On.and,
  ``VerificationMaster.Goldberg.On.or,
  ``VerificationMaster.Goldberg.Over.return_level,
  ``VerificationMaster.Goldberg.Over.chronicle_down,
  ``VerificationMaster.Goldberg.exists_code,
  ``VerificationMaster.Goldberg.Passage.subset_exists,
  ``VerificationMaster.Goldberg.found_code,
  ``VerificationMaster.Goldberg.Over.recover_subset,
  ``VerificationMaster.Goldberg.Passage.fixed_part,
  ``VerificationMaster.Goldberg.Passage.fills,
  ``VerificationMaster.Goldberg.Passage.down_same_seed,
  ``VerificationMaster.Goldberg.recorded_fn,
  ``VerificationMaster.Goldberg.entry_region,
  ``VerificationMaster.Goldberg.entry_claims,
  ``VerificationMaster.Goldberg.entry_labels,
  ``VerificationMaster.Goldberg.ConsistentAt.read,
  ``VerificationMaster.Goldberg.interpreted.small,
  ``VerificationMaster.Goldberg.account_examine,
  ``VerificationMaster.Goldberg.NaturalAt.up,
  ``VerificationMaster.Goldberg.NaturalAt.real,
  ``VerificationMaster.Goldberg.leaf_test,
  ``VerificationMaster.Goldberg.route_test,
  ``VerificationMaster.Goldberg.read_test,
  ``VerificationMaster.Goldberg.decodable,
  ``VerificationMaster.Goldberg.cut_ranked,
  ``VerificationMaster.Goldberg.cut_ranked_relative,
  ``VerificationMaster.Goldberg.Window.derive,
  ``VerificationMaster.Goldberg.allRows_code,
  ``VerificationMaster.Goldberg.allRows_zf,
  ``VerificationMaster.Goldberg.allRules_code,
  ``VerificationMaster.Goldberg.allRules_zf,
  ``VerificationMaster.Goldberg.allExtractions_code,
  ``VerificationMaster.Goldberg.allExtractions_zf,
  ``VerificationMaster.Goldberg.survives_old,
  ``VerificationMaster.Goldberg.survives_greatest,
  ``VerificationMaster.Goldberg.survives_step,
  ``VerificationMaster.Goldberg.passing_old,
  ``VerificationMaster.Goldberg.Report.preserve,
  ``VerificationMaster.Goldberg.FullBook.sample,
  ``VerificationMaster.Goldberg.FullBook.restrict,
  ``VerificationMaster.Goldberg.FullBook.examine_cofinal,
  ``VerificationMaster.Goldberg.FullBook.examine_issued,
  ``VerificationMaster.Goldberg.examine_book,
  ``VerificationMaster.Goldberg.dense,
  ``VerificationMaster.Goldberg.plug_mem,
  ``VerificationMaster.Goldberg.plug_bit,
  ``VerificationMaster.Goldberg.plug_identity,
  ``VerificationMaster.Goldberg.plug_lip,
  ``VerificationMaster.Goldberg.constrain_ok,
  ``VerificationMaster.Goldberg.Diagrams.truth,
  ``VerificationMaster.Goldberg.bind_apply,
  ``VerificationMaster.Goldberg.Realizes.elementary,
  ``VerificationMaster.Goldberg.occurs.compat,
  ``VerificationMaster.Goldberg.Accurate.on,
  ``VerificationMaster.Goldberg.Assembled.contains,
  ``VerificationMaster.Goldberg.Diagrams.equal,
  ``VerificationMaster.Goldberg.token_inj,
  ``VerificationMaster.Goldberg.opcode_token,
  ``VerificationMaster.Goldberg.Desk.mark,
  ``VerificationMaster.Goldberg.Desk.pieces,
  ``VerificationMaster.Goldberg.Desk.prev,
  ``VerificationMaster.Goldberg.Recipe.more,
  ``VerificationMaster.Goldberg.TableHome.write,
  ``VerificationMaster.Goldberg.TableHome.beginScript,
  ``VerificationMaster.Goldberg.TableHome.mergeScripts,
  ``VerificationMaster.Goldberg.Carry.script,
  ``VerificationMaster.Goldberg.desk_zf,
  ``VerificationMaster.Goldberg.desk_hc,
  ``VerificationMaster.Goldberg.Desk.express,
  ``VerificationMaster.Goldberg.Desk.codes,
  ``VerificationMaster.Goldberg.Desk.op,
  ``VerificationMaster.Goldberg.script_read,
  ``VerificationMaster.Goldberg.script_sound,
  ``VerificationMaster.Goldberg.Desk.recipe,
  ``VerificationMaster.Goldberg.Desk.proves,
  ``VerificationMaster.Goldberg.Window.script,
  ``VerificationMaster.Goldberg.opcode_zero,
  ``VerificationMaster.Goldberg.script_truth,
  ``VerificationMaster.Goldberg.serial_rename,
  ``VerificationMaster.Goldberg.option_injection,
  ``VerificationMaster.Goldberg.serial_injective,
  ``VerificationMaster.Goldberg.serial_last,
  ``VerificationMaster.Goldberg.edge_closed,
  ``VerificationMaster.Goldberg.reflection,
  ``VerificationMaster.Goldberg.strata_old,
  ``VerificationMaster.Goldberg.rising_success,
  ``VerificationMaster.Goldberg.rising_tree,
  ``VerificationMaster.Goldberg.finite_segment,
  ``VerificationMaster.Goldberg.finite_cuts,
  ``VerificationMaster.Goldberg.first_bound,
  ``VerificationMaster.Goldberg.flags_lim,
  ``VerificationMaster.Goldberg.tape_real,
  ``VerificationMaster.Goldberg.tape_lim,
  ``VerificationMaster.Goldberg.signTest_code,
  ``VerificationMaster.Goldberg.scoresTest_code,
  ``VerificationMaster.Goldberg.Window.scoresTest_iff,
  ``VerificationMaster.Goldberg.hasScores_code,
  ``VerificationMaster.Goldberg.Window.hasScores_iff,
  ``VerificationMaster.Goldberg.testPair_code,
  ``VerificationMaster.Goldberg.pair_tree,
  ``VerificationMaster.Goldberg.Origin.signed_scores,
  ``VerificationMaster.Goldberg.replace_extra,
  ``VerificationMaster.Goldberg.named_all,
  ``VerificationMaster.Goldberg.named_imp,
  ``VerificationMaster.Goldberg.Arena.next,
  ``VerificationMaster.Goldberg.Arena.start,
  ``VerificationMaster.Goldberg.observed,
  ``VerificationMaster.Goldberg.tag_in,
  ``VerificationMaster.Goldberg.scored,
  ``VerificationMaster.Goldberg.slot_fn,
  ``VerificationMaster.Goldberg.cell_code,
  ``VerificationMaster.Goldberg.cell_iff,
  ``VerificationMaster.Goldberg.real_doublets,
  ``VerificationMaster.Goldberg.hc_closed,
  ``VerificationMaster.Goldberg.hc_iff,
  ``VerificationMaster.Goldberg.hc_pairSet,
  ``VerificationMaster.Goldberg.hc_sing,
  ``VerificationMaster.Goldberg.hc_pair,
  ``VerificationMaster.Goldberg.hc_square,
  ``VerificationMaster.Goldberg.hc_subset,
  ``VerificationMaster.Goldberg.count_image,
  ``VerificationMaster.Goldberg.count_onto,
  ``VerificationMaster.Goldberg.hc_container,
  ``VerificationMaster.Goldberg.wellpart_old,
  ``VerificationMaster.Goldberg.objects_old,
  ``VerificationMaster.Goldberg.object_iff,
  ``VerificationMaster.Goldberg.objects_trans,
  ``VerificationMaster.Goldberg.object_image,
  ``VerificationMaster.Goldberg.Origin.unpack_names,
  ``VerificationMaster.Goldberg.Origin.cited_reading,
  ``VerificationMaster.Goldberg.trace_score,
  ``VerificationMaster.Goldberg.predecessor,
  ``VerificationMaster.Goldberg.real_object,
  ``VerificationMaster.Goldberg.omega_object,
  ``VerificationMaster.Goldberg.read_naturals,
  ``VerificationMaster.Goldberg.NaturalAt.lookup,
  ``VerificationMaster.Goldberg.hc_graph,
  ``VerificationMaster.Goldberg.hc_tuple,
  ``VerificationMaster.Goldberg.Supplies.extend,
  ``VerificationMaster.Goldberg.Origin.supply,
  ``VerificationMaster.Goldberg.issued_positive,
  ``VerificationMaster.Goldberg.issued_sound,
  ``VerificationMaster.Goldberg.stabilizes,
  ``VerificationMaster.Goldberg.steady,
  ``VerificationMaster.Goldberg.prior_equal,
  ``VerificationMaster.Goldberg.no_lex_path,
  ``VerificationMaster.Goldberg.names_in_level,
  ``VerificationMaster.Goldberg.namesOne_code,
  ``VerificationMaster.Goldberg.aleph_fn,
  ``VerificationMaster.Goldberg.aleph_old,
  ``VerificationMaster.Goldberg.next_aleph,
  ``VerificationMaster.Goldberg.aleph_ord,
  ``VerificationMaster.Goldberg.hart_step,
  ``VerificationMaster.Goldberg.aleph_step,
  ``VerificationMaster.Goldberg.aleph_increasing,
  ``VerificationMaster.Goldberg.initial_hart,
  ``VerificationMaster.Goldberg.aleph_initial,
  ``VerificationMaster.Goldberg.aleph_ne,
  ``VerificationMaster.Goldberg.real_below,
  ``VerificationMaster.Goldberg.aleph_ranked,
  ``VerificationMaster.Goldberg.aleph_cut,
  ``VerificationMaster.Goldberg.base_ranked,
  ``VerificationMaster.Goldberg.is_valid,
  ``VerificationMaster.Goldberg.unpack_fn,
  ``VerificationMaster.Goldberg.unpack_old,
  ``VerificationMaster.Goldberg.unpack_surj,
  ``VerificationMaster.Goldberg.unpack_cont,
  ``VerificationMaster.Goldberg.StreamAt.up,
  ``VerificationMaster.Goldberg.subcollapse,
  ``VerificationMaster.Goldberg.success_tree,
  ``VerificationMaster.Goldberg.success_tree_relative,
  ``VerificationMaster.Goldberg.compare_types,
  ``VerificationMaster.Goldberg.successor,
  ``VerificationMaster.Goldberg.successor_relative,
  ``VerificationMaster.Goldberg.first_initial,
  ``VerificationMaster.Goldberg.first_total,
  ``VerificationMaster.Goldberg.first_comparison,
  ``VerificationMaster.Goldberg.first_support,
  ``VerificationMaster.Goldberg.through_first,
  ``VerificationMaster.Goldberg.common_bound_relative,
  ``VerificationMaster.Goldberg.inputAt_code,
  ``VerificationMaster.Goldberg.Origin.inputAt_iff,
  ``VerificationMaster.Goldberg.input_code_below,
  ``VerificationMaster.Goldberg.stream_unique,
  ``VerificationMaster.Goldberg.dual_of_rep,
  ``VerificationMaster.Goldberg.supported_at,
  ``VerificationMaster.Goldberg.support_enlarge,
  ``VerificationMaster.Goldberg.relay_pred,
  ``VerificationMaster.Goldberg.Growing.synchronize,
  ``VerificationMaster.Goldberg.home_zf,
  ``VerificationMaster.Goldberg.home_hc,
  ``VerificationMaster.Goldberg.TableHome.pairing,
  ``VerificationMaster.Goldberg.TableHome.append,
  ``VerificationMaster.Goldberg.TableHome.atomic,
  ``VerificationMaster.Goldberg.TableHome.combine,
  ``VerificationMaster.Goldberg.ticketEdges_mem,
  ``VerificationMaster.Goldberg.ticketEdge_iff,
  ``VerificationMaster.Goldberg.ticket.earlier,
  ``VerificationMaster.Goldberg.ticket.later,
  ``VerificationMaster.Goldberg.ticket.unique,
  ``VerificationMaster.Goldberg.ticket.bounds,
  ``VerificationMaster.Goldberg.ticket.below,
  ``VerificationMaster.Goldberg.issue,
  ``VerificationMaster.Goldberg.all_tickets,
  ``VerificationMaster.Goldberg.seenTicket_code,
  ``VerificationMaster.Goldberg.Window.ticket_iff,
  ``VerificationMaster.Goldberg.Window.ticket_member,
  ``VerificationMaster.Goldberg.timeline_code,
  ``VerificationMaster.Goldberg.timeline_zf,
  ``VerificationMaster.Goldberg.Window.timeline_value,
  ``VerificationMaster.Goldberg.Window.timeline_bound,
  ``VerificationMaster.Goldberg.localOp_code,
  ``VerificationMaster.Goldberg.Window.op_iff,
  ``VerificationMaster.Goldberg.nested_code,
  ``VerificationMaster.Goldberg.prior_code,
  ``VerificationMaster.Goldberg.Window.graphs,
  ``VerificationMaster.Goldberg.num_missing,
  ``VerificationMaster.Goldberg.naturalPair_code,
  ``VerificationMaster.Goldberg.Window.pair_iff,
  ``VerificationMaster.Goldberg.hasTraces_code,
  ``VerificationMaster.Goldberg.hasTraces_iff,
  ``VerificationMaster.Goldberg.hasData_code,
  ``VerificationMaster.Goldberg.hasData_zf,
  ``VerificationMaster.Goldberg.Window.data,
  ``VerificationMaster.Goldberg.report,
  ``VerificationMaster.Goldberg.Passage.truth,
  ``VerificationMaster.Goldberg.Passage.transfer,
  ``VerificationMaster.Goldberg.Passage.ordinal,
  ``VerificationMaster.Goldberg.Passage.level,
  ``VerificationMaster.Goldberg.Passage.embed_level,
  ``VerificationMaster.Goldberg.trial_iff,
  ``VerificationMaster.Goldberg.MovesOn.place,
  ``VerificationMaster.Goldberg.strand_old,
  ``VerificationMaster.Goldberg.follow,
  ``VerificationMaster.Goldberg.truncate_cover,
  ``VerificationMaster.Goldberg.trunc_less,
  ``VerificationMaster.Goldberg.truncate_rank,
  ``VerificationMaster.Goldberg.countable_union,
  ``VerificationMaster.Goldberg.listsAs_code,
  ``VerificationMaster.Goldberg.Window.lists_iff,
  ``VerificationMaster.Goldberg.Window.listed,
  ``VerificationMaster.Goldberg.allowed_code,
  ``VerificationMaster.Goldberg.Window.allowed_iff,
  ``VerificationMaster.Goldberg.plays,
  ``VerificationMaster.Goldberg.unique_play,
  ``VerificationMaster.Goldberg.match_digit,
  ``VerificationMaster.Goldberg.Assembled.realizes,
  ``VerificationMaster.Goldberg.Realizes.three,
  ``VerificationMaster.Goldberg.Realizes.twin_iff,
  ``VerificationMaster.Goldberg.Realizes.incoming,
  ``VerificationMaster.Goldberg.initials_old,
  ``VerificationMaster.Goldberg.LimitBase.higher,
  ``VerificationMaster.Goldberg.LimitBase.many,
  ``VerificationMaster.Goldberg.LimitBase.below,
  ``VerificationMaster.Goldberg.witness,
  ``VerificationMaster.Goldberg.flow_steady,
  ``VerificationMaster.Goldberg.assignOne_exists,
  ``VerificationMaster.Goldberg.guaranteed_iff,
  ``VerificationMaster.Goldberg.guaranteed_total,
  ``VerificationMaster.Goldberg.NamesOne.guaranteed,
  ``VerificationMaster.Goldberg.full_old,
  ``VerificationMaster.Goldberg.full_assign,
  ``VerificationMaster.Goldberg.full_projection,
  ``VerificationMaster.Goldberg.universal,
  ``VerificationMaster.Goldberg.universal_relative,
  ``VerificationMaster.Goldberg.enlarge_bound,
  ``VerificationMaster.Goldberg.varying,
  ``VerificationMaster.Goldberg.visible_at,
  ``VerificationMaster.Goldberg.Report.see,
  ``VerificationMaster.Goldberg.Report.state,
  ``VerificationMaster.Goldberg.bottom_good,
  ``VerificationMaster.Goldberg.collapse_of_bottom,
  ``VerificationMaster.Goldberg.bottom_of_rank,
  ``VerificationMaster.Goldberg.collapse_unique,
  ``VerificationMaster.Goldberg.key_old,
  ``VerificationMaster.Goldberg.key_typed,
  ``VerificationMaster.Goldberg.hit_key,
  ``VerificationMaster.Goldberg.blocks_length,
  ``VerificationMaster.Goldberg.prepared_code,
  ``VerificationMaster.Goldberg.prepared_zf,
  ``VerificationMaster.Goldberg.window_self,
  ``VerificationMaster.Goldberg.Window.home,
  ``VerificationMaster.Goldberg.Window.up,
  ``VerificationMaster.Goldberg.Window.descend,
  ``VerificationMaster.Goldberg.Window.down0,
  ``VerificationMaster.Goldberg.Window.down1,
  ``VerificationMaster.Goldberg.Window.down2,
  ``VerificationMaster.Goldberg.Window.down3,
  ``VerificationMaster.Goldberg.Window.down4,
  ``VerificationMaster.Goldberg.Window.down5,
  ``VerificationMaster.Goldberg.Window.index_iff,
  ``VerificationMaster.Goldberg.Window.test_iff,
  ``VerificationMaster.Goldberg.Window.word_iff,
  ``VerificationMaster.Goldberg.Window.document_iff,
  ``VerificationMaster.Goldberg.Window.names,
  ``VerificationMaster.Goldberg.windowCode.binary,
  ``VerificationMaster.Goldberg.within_iff,
  ``VerificationMaster.Goldberg.window_tree,
  ``VerificationMaster.Goldberg.Window.test,
  ``VerificationMaster.Goldberg.Window.domain,
  ``VerificationMaster.Goldberg.Window.accepts_zf,
  ``VerificationMaster.Goldberg.Window.interpret,
  ``VerificationMaster.Goldberg.Window.legal_iff,
  ``VerificationMaster.Goldberg.Window.hit_iff,
  ``VerificationMaster.Goldberg.PathTo.reaches,
  ``VerificationMaster.Goldberg.RootedIn.bare,
  ``VerificationMaster.Goldberg.depth_path,
  ``VerificationMaster.Goldberg.Bare.rooted_in,
  ``VerificationMaster.Goldberg.rooted_code,
  ``VerificationMaster.Goldberg.internal_limit,
  ``VerificationMaster.Goldberg.realizes,
  ``VerificationMaster.Goldberg.Desk.legal7,
  ``VerificationMaster.Goldberg.Desk.tests7,
  ``VerificationMaster.Goldberg.Desk.word_rel,
  ``VerificationMaster.Goldberg.Desk.document_rel,
  ``VerificationMaster.Goldberg.Desk.document_iff,
  ``VerificationMaster.Goldberg.Desk.index_iff,
  ``VerificationMaster.Goldberg.Desk.test_iff,
  ``VerificationMaster.Goldberg.Desk.word_iff,
  ``VerificationMaster.Goldberg.signal_eq,
  ``VerificationMaster.Goldberg.signal_agree,
  ``VerificationMaster.Goldberg.signal_small,
  ``VerificationMaster.Goldberg.recording
]
#print UniversalDet.ModelsZF
#print UniversalDet.ModelsZFC
#print UniversalDet.Boundary.AD
#print UniversalDet.Boundary.RealInner
#print UniversalDet.Boundary.IsLR
#print UniversalDet.Boundary.OrdinalUA
#print UniversalDet.Forcing.DC
#print VerificationMaster.SuslinSelect.Closed
#print VerificationMaster.SuslinSelect.Represented
#print VerificationMaster.Goldberg.Accessible
#print VerificationMaster.Goldberg.HasKeys
#print VerificationMaster.Goldberg.keyed
#print VerificationMaster.Goldberg.fullDomain
#print VerificationMaster.Goldberg.rowOf
#print VerificationMaster.Goldberg.hasStreams
#print VerificationMaster.Goldberg.recordsSet
#print VerificationMaster.Goldberg.indexOf
#print VerificationMaster.Goldberg.indexAt
#print VerificationMaster.Goldberg.fallback
#print VerificationMaster.Goldberg.wording
#print VerificationMaster.Goldberg.stitch
#print VerificationMaster.Goldberg.markedName
#print VerificationMaster.Goldberg.pointText
#print VerificationMaster.Goldberg.signet
#print VerificationMaster.Goldberg.alphabet
#print VerificationMaster.Goldberg.AllNames
#print VerificationMaster.Goldberg.anchors
#print VerificationMaster.Goldberg.augmented
#print VerificationMaster.Goldberg.Answer
#print VerificationMaster.Goldberg.indicates
#print VerificationMaster.Goldberg.firstLaw
#print VerificationMaster.Goldberg.secondMove
#print VerificationMaster.Goldberg.Away
#print VerificationMaster.Goldberg.Clusters
#print VerificationMaster.Goldberg.asks
#print VerificationMaster.Goldberg.Request
#print VerificationMaster.Goldberg.FiniteGraphs
#print VerificationMaster.Goldberg.routine
#print VerificationMaster.Goldberg.addTest
#print VerificationMaster.Goldberg.mulTest
#print VerificationMaster.Goldberg.cantorIndex
#print VerificationMaster.Goldberg.askFive
#print VerificationMaster.Goldberg.agreesOnBatch
#print VerificationMaster.Goldberg.haveCopy
#print VerificationMaster.Goldberg.earlyName
#print VerificationMaster.Goldberg.assigned
#print VerificationMaster.Goldberg.assignment
#print VerificationMaster.Goldberg.admissible
#print VerificationMaster.Goldberg.Locked
#print VerificationMaster.Goldberg.Cascade
#print VerificationMaster.Goldberg.Approx
#print VerificationMaster.Goldberg.depthAt
#print VerificationMaster.Goldberg.reachesRoot
#print VerificationMaster.Goldberg.legal
#print VerificationMaster.Goldberg.hit
#print VerificationMaster.Goldberg.FoundIn
#print VerificationMaster.Goldberg.Bisim
#print VerificationMaster.Goldberg.SameSet
#print VerificationMaster.Goldberg.rowNo
#print VerificationMaster.Goldberg.blockKey
#print VerificationMaster.Goldberg.BlockLess
#print VerificationMaster.Goldberg.live
#print VerificationMaster.Goldberg.moment
#print VerificationMaster.Goldberg.context
#print VerificationMaster.Goldberg.Board
#print VerificationMaster.Goldberg.depicts
#print VerificationMaster.Goldberg.boardSeen
#print VerificationMaster.Goldberg.batchOK
#print VerificationMaster.Goldberg.rawBoard
#print VerificationMaster.Goldberg.written
#print VerificationMaster.Goldberg.FullBook
#print VerificationMaster.Goldberg.Sampled
#print VerificationMaster.Goldberg.cited
#print VerificationMaster.Goldberg.traces
#print VerificationMaster.Goldberg.brief
#print VerificationMaster.Goldberg.examine
#print VerificationMaster.Goldberg.flagText
#print VerificationMaster.Goldberg.flagWord
#print VerificationMaster.Goldberg.flagKey
#print VerificationMaster.Goldberg.Accumulates
#print VerificationMaster.Goldberg.Tracks
#print VerificationMaster.Goldberg.normAt
#print VerificationMaster.Goldberg.yesTree
#print VerificationMaster.Goldberg.noTree
#print VerificationMaster.Goldberg.File
#print VerificationMaster.Goldberg.agreesOn
#print VerificationMaster.Goldberg.conforms
#print VerificationMaster.Goldberg.candidates
#print VerificationMaster.Goldberg.canonicalLevels
#print VerificationMaster.Goldberg.Carry
#print VerificationMaster.Goldberg.thread
#print VerificationMaster.Goldberg.listing
#print VerificationMaster.Goldberg.relationOf
#print VerificationMaster.Goldberg.region
#print VerificationMaster.Goldberg.claims
#print VerificationMaster.Goldberg.labelsOf
#print VerificationMaster.Goldberg.Between
#print VerificationMaster.Goldberg.Decreases
#print VerificationMaster.Goldberg.Piece
#print VerificationMaster.Goldberg.Assembled
#print VerificationMaster.Goldberg.CheckTable
#print VerificationMaster.Goldberg.Account
#print VerificationMaster.Goldberg.strata
#print VerificationMaster.Goldberg.Ledger
#print VerificationMaster.Goldberg.Chronicle
#print VerificationMaster.Goldberg.gameRules
#print VerificationMaster.Goldberg.directs
#print VerificationMaster.Goldberg.qualified
#print VerificationMaster.Goldberg.cofinalLists
#print VerificationMaster.Goldberg.diagonalBook
#print VerificationMaster.Goldberg.deck
#print VerificationMaster.Goldberg.Grid
#print VerificationMaster.Goldberg.cellAt
#print VerificationMaster.Goldberg.Earliest
#print VerificationMaster.Goldberg.CollectionOf
#print VerificationMaster.Goldberg.Joined
#print VerificationMaster.Goldberg.Compatible
#print VerificationMaster.Goldberg.terrain
#print VerificationMaster.Goldberg.dataSet
#print VerificationMaster.Goldberg.readings
#print VerificationMaster.Goldberg.Growing
#print VerificationMaster.Goldberg.composed
#print VerificationMaster.Goldberg.combineText
#print VerificationMaster.Goldberg.Starts
#print VerificationMaster.Goldberg.pay
#print VerificationMaster.Goldberg.Rated
#print VerificationMaster.Goldberg.Controls
#print VerificationMaster.Goldberg.Beats
#print VerificationMaster.Goldberg.Precedes
#print VerificationMaster.Goldberg.gaps
#print VerificationMaster.Goldberg.markedCopies
#print VerificationMaster.Goldberg.Takes
#print VerificationMaster.Goldberg.ConsistentEntry
#print VerificationMaster.Goldberg.Preserves
#print VerificationMaster.Goldberg.numberOf
#print VerificationMaster.Goldberg.FirstLong
#print VerificationMaster.Goldberg.hasParts
#print VerificationMaster.Goldberg.productSet
#print VerificationMaster.Goldberg.Decodable
#print VerificationMaster.Goldberg.Defeats
#print VerificationMaster.Goldberg.denseAt
#print VerificationMaster.Goldberg.denseSlot
#print VerificationMaster.Goldberg.frame
#print VerificationMaster.Goldberg.Dictionary
#print VerificationMaster.Goldberg.contextOf
#print VerificationMaster.Goldberg.Reading
#print VerificationMaster.Goldberg.Cross
#print VerificationMaster.Goldberg.front
#print VerificationMaster.Goldberg.labelRow
#print VerificationMaster.Goldberg.markBits
#print VerificationMaster.Goldberg.stamp
#print VerificationMaster.Goldberg.erase
#print VerificationMaster.Goldberg.checkedEdge
#print VerificationMaster.Goldberg.Registers
#print VerificationMaster.Goldberg.CoveredOrigins
#print VerificationMaster.Goldberg.Edge
#print VerificationMaster.Goldberg.MovesTo
#print VerificationMaster.Goldberg.Remains
#print VerificationMaster.Goldberg.OnRun
#print VerificationMaster.Goldberg.writes
#print VerificationMaster.Goldberg.Envelope
#print VerificationMaster.Goldberg.definedBy
#print VerificationMaster.Goldberg.useLine
#print VerificationMaster.Goldberg.RepresentsStep
#print VerificationMaster.Goldberg.Pending
#print VerificationMaster.Goldberg.nextSignals
#print VerificationMaster.Goldberg.advance
#print VerificationMaster.Goldberg.FoundTest
#print VerificationMaster.Goldberg.Fault
#print VerificationMaster.Goldberg.fiber
#print VerificationMaster.Goldberg.chosen
#print VerificationMaster.Goldberg.omegaLimit
#print VerificationMaster.Goldberg.hasHome
#print VerificationMaster.Goldberg.indexedBy
#print VerificationMaster.Goldberg.Route
#print VerificationMaster.Goldberg.Reachable
#print VerificationMaster.Goldberg.FirstCheck
#print VerificationMaster.Goldberg.CheckOrigin
#print VerificationMaster.Goldberg.firstCode
#print VerificationMaster.Goldberg.appears
#print VerificationMaster.Goldberg.ticketRank
#print VerificationMaster.Goldberg.Early
#print VerificationMaster.Goldberg.firstSup
#print VerificationMaster.Goldberg.resultAt
#print VerificationMaster.Goldberg.Includes
#print VerificationMaster.Goldberg.forked
#print VerificationMaster.Goldberg.snapshot
#print VerificationMaster.Goldberg.readFrame
#print VerificationMaster.Goldberg.RankedBelow
#print VerificationMaster.Goldberg.LimitBase
#print VerificationMaster.Goldberg.actualParts
#print VerificationMaster.Goldberg.Duel
#print VerificationMaster.Goldberg.gameRank
#print VerificationMaster.Goldberg.Gloss
#print VerificationMaster.Goldberg.draw
#print VerificationMaster.Goldberg.grid
#print VerificationMaster.Goldberg.Displays
#print VerificationMaster.Goldberg.validList
#print VerificationMaster.Goldberg.localBody
#print VerificationMaster.Goldberg.LocalRel
#print VerificationMaster.Goldberg.unpackMove
#print VerificationMaster.Goldberg.heightMap
#print VerificationMaster.Goldberg.orderFence
#print VerificationMaster.Goldberg.fenced
#print VerificationMaster.Goldberg.TestDomain
#print VerificationMaster.Goldberg.ChartShape
#print VerificationMaster.Goldberg.ChartRecipe
#print VerificationMaster.Goldberg.localHit
#print VerificationMaster.Goldberg.recognized
#print VerificationMaster.Goldberg.horizon
#print VerificationMaster.Goldberg.detected
#print VerificationMaster.Goldberg.NamesOne
#print VerificationMaster.Goldberg.alone
#print VerificationMaster.Goldberg.InputAt
#print VerificationMaster.Goldberg.inscribed
#print VerificationMaster.Goldberg.pinnedArgs
#print VerificationMaster.Goldberg.atIndex
#print VerificationMaster.Goldberg.MarkedValue
#print VerificationMaster.Goldberg.hereditary
#print VerificationMaster.Goldberg.accepts
#print VerificationMaster.Goldberg.ordinalRank
#print VerificationMaster.Goldberg.recordAt
#print VerificationMaster.Goldberg.lastIndex
#print VerificationMaster.Goldberg.readsName
#print VerificationMaster.Goldberg.adjoinLaw
#print VerificationMaster.Goldberg.selects
#print VerificationMaster.Goldberg.usable
#print VerificationMaster.Goldberg.firstValue
#print VerificationMaster.Goldberg.stamped
#print VerificationMaster.Goldberg.EmbedsDown
#print VerificationMaster.Goldberg.LessHeight
#print VerificationMaster.Goldberg.ChartFor
#print VerificationMaster.Goldberg.typeOfOrder
#print VerificationMaster.Goldberg.number
#print VerificationMaster.Goldberg.length
#print VerificationMaster.Goldberg.Later
#print VerificationMaster.Goldberg.lexEdges
#print VerificationMaster.Goldberg.SameTo
#print VerificationMaster.Goldberg.Earlier
#print VerificationMaster.Goldberg.line
#print VerificationMaster.Goldberg.Lifts
#print VerificationMaster.Goldberg.Safe
#print VerificationMaster.Goldberg.Transition
#print VerificationMaster.Goldberg.Lip
#print VerificationMaster.Goldberg.Delayed
#print VerificationMaster.Goldberg.listValue
#print VerificationMaster.Goldberg.localWord
#print VerificationMaster.Goldberg.localDoc
#print VerificationMaster.Goldberg.localName
#print VerificationMaster.Goldberg.Over
#print VerificationMaster.Goldberg.tableLine
#print VerificationMaster.Goldberg.NaturalAt
#print VerificationMaster.Goldberg.indexed
#print VerificationMaster.Goldberg.idx
#print VerificationMaster.Goldberg.tapeFields
#print VerificationMaster.Goldberg.hasBoard
#print VerificationMaster.Goldberg.moveAddress
#print VerificationMaster.Goldberg.moveNumber
#print VerificationMaster.Goldberg.playsFor
#print VerificationMaster.Goldberg.atRound
#print VerificationMaster.Goldberg.digitSide
#print VerificationMaster.Goldberg.output
#print VerificationMaster.Goldberg.writeGraph
#print VerificationMaster.Goldberg.graph
#print VerificationMaster.Goldberg.addressFor
#print VerificationMaster.Goldberg.stack
#print VerificationMaster.Goldberg.fetch
#print VerificationMaster.Goldberg.NameClosed
#print VerificationMaster.Goldberg.SimpleKeys
#print VerificationMaster.Goldberg.codec
#print VerificationMaster.Goldberg.decodeAnchor
#print VerificationMaster.Goldberg.viaKey
#print VerificationMaster.Goldberg.namable
#print VerificationMaster.Goldberg.tupleOf
#print VerificationMaster.Goldberg.decodeName
#print VerificationMaster.Goldberg.boxName
#print VerificationMaster.Goldberg.boxes
#print VerificationMaster.Goldberg.area
#print VerificationMaster.Goldberg.width
#print VerificationMaster.Goldberg.item
#print VerificationMaster.Goldberg.viewAt
#print VerificationMaster.Goldberg.mark
#print VerificationMaster.Goldberg.notes
#print VerificationMaster.Goldberg.Scan
#print VerificationMaster.Goldberg.ports
#print VerificationMaster.Goldberg.Answers
#print VerificationMaster.Goldberg.score
#print VerificationMaster.Goldberg.Order
#print VerificationMaster.Goldberg.actualBottom
#print VerificationMaster.Goldberg.chartBound
#print VerificationMaster.Goldberg.Desc
#print VerificationMaster.Goldberg.Weak
#print VerificationMaster.Goldberg.Bottom
#print VerificationMaster.Goldberg.Proper
#print VerificationMaster.Goldberg.lengthOf
#print VerificationMaster.Goldberg.ordinalScore
#print VerificationMaster.Goldberg.scores
#print VerificationMaster.Goldberg.pointAt
#print VerificationMaster.Goldberg.Bare
#print VerificationMaster.Goldberg.entryAt
#print VerificationMaster.Goldberg.Origin
#print VerificationMaster.Goldberg.parameterCode
#print VerificationMaster.Goldberg.carryInput
#print VerificationMaster.Goldberg.arg
#print VerificationMaster.Goldberg.param
#print VerificationMaster.Goldberg.extend
#print VerificationMaster.Goldberg.bitAt
#print VerificationMaster.Goldberg.root
#print VerificationMaster.Goldberg.kid
#print VerificationMaster.Goldberg.Follow
#print VerificationMaster.Goldberg.Walk
#print VerificationMaster.Goldberg.Miss
#print VerificationMaster.Goldberg.Script
#print VerificationMaster.Goldberg.Flow
#print VerificationMaster.Goldberg.localTrial
#print VerificationMaster.Goldberg.playBook
#print VerificationMaster.Goldberg.board
#print VerificationMaster.Goldberg.MovesOn
#print VerificationMaster.Goldberg.CanPlay
#print VerificationMaster.Goldberg.pulled
#print VerificationMaster.Goldberg.Samples
#print VerificationMaster.Goldberg.precedes
#print VerificationMaster.Goldberg.priority
#print VerificationMaster.Goldberg.leadTest
#print VerificationMaster.Goldberg.Assign
#print VerificationMaster.Goldberg.desk
#print VerificationMaster.Goldberg.valueAt
#print VerificationMaster.Goldberg.primitives
#print VerificationMaster.Goldberg.instruction
#print VerificationMaster.Goldberg.scripted
#print VerificationMaster.Goldberg.documents
#print VerificationMaster.Goldberg.Project
#print VerificationMaster.Goldberg.Positive
#print VerificationMaster.Goldberg.Both
#print VerificationMaster.Goldberg.columnAt
#print VerificationMaster.Goldberg.Unpacks
#print VerificationMaster.Goldberg.TripleLaw
#print VerificationMaster.Goldberg.Raw
#print VerificationMaster.Goldberg.Dual
#print VerificationMaster.Goldberg.SupportAt
#print VerificationMaster.Goldberg.rawHit
#print VerificationMaster.Goldberg.rawPair
#print VerificationMaster.Goldberg.rawEval
#print VerificationMaster.Goldberg.five
#print VerificationMaster.Goldberg.CoveredLevels
#print VerificationMaster.Goldberg.RealCover
#print VerificationMaster.Goldberg.RankedCover
#print VerificationMaster.Goldberg.cutMap
#print VerificationMaster.Goldberg.readStart
#print VerificationMaster.Goldberg.layer
#print VerificationMaster.Goldberg.readLayer
#print VerificationMaster.Goldberg.readFinish
#print VerificationMaster.Goldberg.ReadingLaws
#print VerificationMaster.Goldberg.facts
#print VerificationMaster.Goldberg.boundedArgs
#print VerificationMaster.Goldberg.queryAt
#print VerificationMaster.Goldberg.queryGraph
#print VerificationMaster.Goldberg.listHas
#print VerificationMaster.Goldberg.interpreted
#print VerificationMaster.Goldberg.recordSet
#print VerificationMaster.Goldberg.repaired
#print VerificationMaster.Goldberg.recoverSet
#print VerificationMaster.Goldberg.directory
#print VerificationMaster.Goldberg.IndexBook
#print VerificationMaster.Goldberg.Succeeds
#print VerificationMaster.Goldberg.checkTest
#print VerificationMaster.Goldberg.comesBefore
#print VerificationMaster.Goldberg.secondLaw
#print VerificationMaster.Goldberg.On
#print VerificationMaster.Goldberg.DecideOn
#print VerificationMaster.Goldberg.ContinuousAt
#print VerificationMaster.Goldberg.roster
#print VerificationMaster.Goldberg.weights
#print VerificationMaster.Goldberg.entry
#print VerificationMaster.Goldberg.recorded
#print VerificationMaster.Goldberg.ConsistentAt
#print VerificationMaster.Goldberg.allRows
#print VerificationMaster.Goldberg.allRules
#print VerificationMaster.Goldberg.allExtractions
#print VerificationMaster.Goldberg.ClosedEdges
#print VerificationMaster.Goldberg.Postfixed
#print VerificationMaster.Goldberg.survives
#print VerificationMaster.Goldberg.passing
#print VerificationMaster.Goldberg.Dense
#print VerificationMaster.Goldberg.plug
#print VerificationMaster.Goldberg.constrain
#print VerificationMaster.Goldberg.occurs
#print VerificationMaster.Goldberg.location
#print VerificationMaster.Goldberg.spaceOf
#print VerificationMaster.Goldberg.Accurate
#print VerificationMaster.Goldberg.Diagrams
#print VerificationMaster.Goldberg.token
#print VerificationMaster.Goldberg.serial
#print VerificationMaster.Goldberg.opcode
#print VerificationMaster.Goldberg.prior
#print VerificationMaster.Goldberg.Pieces
#print VerificationMaster.Goldberg.Recipe
#print VerificationMaster.Goldberg.CorrectScript
#print VerificationMaster.Goldberg.Proved
#print VerificationMaster.Goldberg.Desk
#print VerificationMaster.Goldberg.EdgeStable
#print VerificationMaster.Goldberg.rises
#print VerificationMaster.Goldberg.binaryExpress
#print VerificationMaster.Goldberg.flags
#print VerificationMaster.Goldberg.tape
#print VerificationMaster.Goldberg.signTest
#print VerificationMaster.Goldberg.scoresTest
#print VerificationMaster.Goldberg.hasScores
#print VerificationMaster.Goldberg.testPair
#print VerificationMaster.Goldberg.Extra
#print VerificationMaster.Goldberg.Arena
#print VerificationMaster.Goldberg.Sketch
#print VerificationMaster.Goldberg.slot
#print VerificationMaster.Goldberg.tagMark
#print VerificationMaster.Goldberg.cell
#print VerificationMaster.Goldberg.HasDoublets
#print VerificationMaster.Goldberg.wellpart
#print VerificationMaster.Goldberg.objects
#print VerificationMaster.Goldberg.addOne
#print VerificationMaster.Goldberg.Supplies
#print VerificationMaster.Goldberg.issued
#print VerificationMaster.Goldberg.Shrinks
#print VerificationMaster.Goldberg.aleph
#print VerificationMaster.Goldberg.Valid
#print VerificationMaster.Goldberg.unpack
#print VerificationMaster.Goldberg.StreamAt
#print VerificationMaster.Goldberg.OntoPart
#print VerificationMaster.Goldberg.inputAt
#print VerificationMaster.Goldberg.relay
#print VerificationMaster.Goldberg.Lineage
#print VerificationMaster.Goldberg.TableHome
#print VerificationMaster.Goldberg.earlierEdge
#print VerificationMaster.Goldberg.ticketEdges
#print VerificationMaster.Goldberg.ticket
#print VerificationMaster.Goldberg.seenTicket
#print VerificationMaster.Goldberg.timeline
#print VerificationMaster.Goldberg.localOp
#print VerificationMaster.Goldberg.naturalPair
#print VerificationMaster.Goldberg.hasTraces
#print VerificationMaster.Goldberg.hasData
#print VerificationMaster.Goldberg.Report
#print VerificationMaster.Goldberg.Approaches
#print VerificationMaster.Goldberg.Passage
#print VerificationMaster.Goldberg.LegalMove
#print VerificationMaster.Goldberg.trial
#print VerificationMaster.Goldberg.strand
#print VerificationMaster.Goldberg.truncateMap
#print VerificationMaster.Goldberg.listsAs
#print VerificationMaster.Goldberg.allowed
#print VerificationMaster.Goldberg.opp
#print VerificationMaster.Goldberg.lead
#print VerificationMaster.Goldberg.Prefix
#print VerificationMaster.Goldberg.Run
#print VerificationMaster.Goldberg.Twins
#print VerificationMaster.Goldberg.Realizes
#print VerificationMaster.Goldberg.initials
#print VerificationMaster.Goldberg.logBook
#print VerificationMaster.Goldberg.packet
#print VerificationMaster.Goldberg.uniqueAt
#print VerificationMaster.Goldberg.assignOne
#print VerificationMaster.Goldberg.guaranteed
#print VerificationMaster.Goldberg.full
#print VerificationMaster.Goldberg.visible
#print VerificationMaster.Goldberg.nearEdge
#print VerificationMaster.Goldberg.prepared
#print VerificationMaster.Goldberg.Window
#print VerificationMaster.Goldberg.within
#print VerificationMaster.Goldberg.windowCode
#print VerificationMaster.Goldberg.PathTo
#print VerificationMaster.Goldberg.RootedIn
#print VerificationMaster.Goldberg.document
#print VerificationMaster.Goldberg.tested
#print VerificationMaster.Goldberg.wordTest
#print VerificationMaster.Goldberg.instrument
#print VerificationMaster.Goldberg.signal
#print VerificationMaster.Goldberg.Progresses
#print VerificationMaster.Goldberg.gesture
#print VerificationMaster.Goldberg.record
#print axioms VerificationMaster.Goldberg.IndexBook.at_node
#print axioms VerificationMaster.Goldberg.IndexBook.accessible
#print axioms VerificationMaster.Goldberg.present_objects
#print axioms VerificationMaster.Goldberg.Gloss.account
#print axioms VerificationMaster.Goldberg.graph_on_eq
#print axioms VerificationMaster.Goldberg.same_number
#print axioms VerificationMaster.Goldberg.same_mark
#print axioms VerificationMaster.Goldberg.Arena.all_depths
#print axioms VerificationMaster.Goldberg.Arena.information
#print axioms VerificationMaster.Goldberg.keyed_rel
#print axioms VerificationMaster.Goldberg.Origin.full_key
#print axioms VerificationMaster.Goldberg.all_ordinals
#print axioms VerificationMaster.Goldberg.goldberg420
#print axioms VerificationMaster.Goldberg.ordinal_ua
#print axioms VerificationMaster.Goldberg.relative
#print axioms VerificationMaster.Goldberg.ordinal_pair
#print axioms VerificationMaster.Goldberg.fullDomain_code
#print axioms VerificationMaster.Goldberg.fullDomain_zf
#print axioms VerificationMaster.Goldberg.Window.full
#print axioms VerificationMaster.Goldberg.full_square
#print axioms VerificationMaster.Goldberg.rowOf_code
#print axioms VerificationMaster.Goldberg.Window.rowOf_iff
#print axioms VerificationMaster.Goldberg.hasStreams_code
#print axioms VerificationMaster.Goldberg.all_streams
#print axioms VerificationMaster.Goldberg.Window.streams_eq
#print axioms VerificationMaster.Goldberg.records_iff
#print axioms VerificationMaster.Goldberg.record_small
#print axioms VerificationMaster.Goldberg.record_list
#print axioms VerificationMaster.Goldberg.indexOf_injective
#print axioms VerificationMaster.Goldberg.wording_at
#print axioms VerificationMaster.Goldberg.marked_index
#print axioms VerificationMaster.Goldberg.wording_marked
#print axioms VerificationMaster.Goldberg.marked_in
#print axioms VerificationMaster.Goldberg.cantor_names
#print axioms VerificationMaster.Goldberg.signet_in
#print axioms VerificationMaster.Goldberg.signet_names
#print axioms VerificationMaster.Goldberg.Origin.finite_graphs
#print axioms VerificationMaster.Goldberg.Origin.unpack
#print axioms VerificationMaster.Goldberg.pair_project
#print axioms VerificationMaster.Goldberg.crossed
#print axioms VerificationMaster.Goldberg.analytic
#print axioms VerificationMaster.Goldberg.AllNames.here
#print axioms VerificationMaster.Goldberg.AllNames.make
#print axioms VerificationMaster.Goldberg.AllNames.inside
#print axioms VerificationMaster.Goldberg.AllNames.two
#print axioms VerificationMaster.Goldberg.AllNames.ordered
#print axioms VerificationMaster.Goldberg.Origin.ordinal_name
#print axioms VerificationMaster.Goldberg.Origin.stage_name
#print axioms VerificationMaster.Goldberg.reply
#print axioms VerificationMaster.Goldberg.reply_at
#print axioms VerificationMaster.Goldberg.indicates_code
#print axioms VerificationMaster.Goldberg.indicates_iff
#print axioms VerificationMaster.Goldberg.firstLaw_code
#print axioms VerificationMaster.Goldberg.Window.firstLaw_iff
#print axioms VerificationMaster.Goldberg.secondMove_code
#print axioms VerificationMaster.Goldberg.outside
#print axioms VerificationMaster.Goldberg.away_test
#print axioms VerificationMaster.Goldberg.not_at
#print axioms VerificationMaster.Goldberg.null_prefix
#print axioms VerificationMaster.Goldberg.ask_all
#print axioms VerificationMaster.Goldberg.tune_all
#print axioms VerificationMaster.Goldberg.requests
#print axioms VerificationMaster.Goldberg.routine_iff
#print axioms VerificationMaster.Goldberg.add_test_iff
#print axioms VerificationMaster.Goldberg.mul_test_iff
#print axioms VerificationMaster.Goldberg.add_test_code
#print axioms VerificationMaster.Goldberg.mul_test_code
#print axioms VerificationMaster.Goldberg.cantor_index_code
#print axioms VerificationMaster.Goldberg.cantor_index_iff
#print axioms VerificationMaster.Goldberg.askFive_code
#print axioms VerificationMaster.Goldberg.Window.pickEval
#print axioms VerificationMaster.Goldberg.Window.askFive_iff
#print axioms VerificationMaster.Goldberg.agreesOnBatch_code
#print axioms VerificationMaster.Goldberg.Window.agreesOnBatch_iff
#print axioms VerificationMaster.Goldberg.copy_code
#print axioms VerificationMaster.Goldberg.copy_early
#print axioms VerificationMaster.Goldberg.Growing.descending
#print axioms VerificationMaster.Goldberg.Growing.every_tuple
#print axioms VerificationMaster.Goldberg.Growing.assemble
#print axioms VerificationMaster.Goldberg.assigned_rel
#print axioms VerificationMaster.Goldberg.Origin.assignment_old
#print axioms VerificationMaster.Goldberg.Origin.assignment_iff
#print axioms VerificationMaster.Goldberg.Origin.assignment_value
#print axioms VerificationMaster.Goldberg.Realizes.same_image
#print axioms VerificationMaster.Goldberg.Realizes.member
#print axioms VerificationMaster.Goldberg.Realizes.coincide
#print axioms VerificationMaster.Goldberg.Realizes.contain
#print axioms VerificationMaster.Goldberg.positive_set
#print axioms VerificationMaster.Goldberg.admissible_old
#print axioms VerificationMaster.Goldberg.admissible_qualified
#print axioms VerificationMaster.Goldberg.admissible_of
#print axioms VerificationMaster.Goldberg.empty_real
#print axioms VerificationMaster.Goldberg.approximation
#print axioms VerificationMaster.Goldberg.step
#print axioms VerificationMaster.Goldberg.depth_step
#print axioms VerificationMaster.Goldberg.depth_code
#print axioms VerificationMaster.Goldberg.depth_in
#print axioms VerificationMaster.Goldberg.Bare.depth
#print axioms VerificationMaster.Goldberg.Passage.bare_down
#print axioms VerificationMaster.Goldberg.bare_old
#print axioms VerificationMaster.Goldberg.Desk.legal_rel
#print axioms VerificationMaster.Goldberg.Desk.legal_iff
#print axioms VerificationMaster.Goldberg.tuple_two
#print axioms VerificationMaster.Goldberg.Desk.two
#print axioms VerificationMaster.Goldberg.Desk.binary
#print axioms VerificationMaster.Goldberg.Desk.hit_iff
#print axioms VerificationMaster.Goldberg.Desk.hit_rel
#print axioms VerificationMaster.Goldberg.bisim_test
#print axioms VerificationMaster.Goldberg.same_set_test
#print axioms VerificationMaster.Goldberg.found_in_test
#print axioms VerificationMaster.Goldberg.bisim_sound
#print axioms VerificationMaster.Goldberg.same_set
#print axioms VerificationMaster.Goldberg.lookup
#print axioms VerificationMaster.Goldberg.compare_blocks
#print axioms VerificationMaster.Goldberg.live_fn
#print axioms VerificationMaster.Goldberg.moment_fn
#print axioms VerificationMaster.Goldberg.context_fn
#print axioms VerificationMaster.Goldberg.code_board
#print axioms VerificationMaster.Goldberg.initial
#print axioms VerificationMaster.Goldberg.board_pred
#print axioms VerificationMaster.Goldberg.depicts_iff
#print axioms VerificationMaster.Goldberg.boardSeen_code
#print axioms VerificationMaster.Goldberg.boardSeen_zf
#print axioms VerificationMaster.Goldberg.Early.boardSeen_end
#print axioms VerificationMaster.Goldberg.rawBoard_code
#print axioms VerificationMaster.Goldberg.rawBoard_start
#print axioms VerificationMaster.Goldberg.Window.board_points
#print axioms VerificationMaster.Goldberg.Early.board_end
#print axioms VerificationMaster.Goldberg.Passage.inject
#print axioms VerificationMaster.Goldberg.Passage.short_book
#print axioms VerificationMaster.Goldberg.Over.graph_down
#print axioms VerificationMaster.Goldberg.book_of_game
#print axioms VerificationMaster.Goldberg.book_positive
#print axioms VerificationMaster.Goldberg.FullBook.input
#print axioms VerificationMaster.Goldberg.FullBook.onto
#print axioms VerificationMaster.Goldberg.FullBook.param
#print axioms VerificationMaster.Goldberg.FullBook.val
#print axioms VerificationMaster.Goldberg.FullBook.sample_prepare
#print axioms VerificationMaster.Goldberg.Desk.origin_rel
#print axioms VerificationMaster.Goldberg.ht_brief
#print axioms VerificationMaster.Goldberg.local_examine
#print axioms VerificationMaster.Goldberg.flag_iff
#print axioms VerificationMaster.Goldberg.flag_simple
#print axioms VerificationMaster.Goldberg.Reading.alphabet_seed
#print axioms VerificationMaster.Goldberg.Reading.alphabet_definition
#print axioms VerificationMaster.Goldberg.note_bound
#print axioms VerificationMaster.Goldberg.represent
#print axioms VerificationMaster.Goldberg.limit_support
#print axioms VerificationMaster.Goldberg.bounded_supports
#print axioms VerificationMaster.Goldberg.below_limit_successor
#print axioms VerificationMaster.Goldberg.gather
#print axioms VerificationMaster.Goldberg.File.stored
#print axioms VerificationMaster.Goldberg.File.entries
#print axioms VerificationMaster.Goldberg.File.yes
#print axioms VerificationMaster.Goldberg.File.no
#print axioms VerificationMaster.Goldberg.roster_fn
#print axioms VerificationMaster.Goldberg.candidates_old
#print axioms VerificationMaster.Goldberg.conforms.takes
#print axioms VerificationMaster.Goldberg.agreesOn.preserves
#print axioms VerificationMaster.Goldberg.canonicalLevels_code
#print axioms VerificationMaster.Goldberg.levels_zf
#print axioms VerificationMaster.Goldberg.Window.contains
#print axioms VerificationMaster.Goldberg.carry_down
#print axioms VerificationMaster.Goldberg.carry_up
#print axioms VerificationMaster.Goldberg.Carry.derive
#print axioms VerificationMaster.Goldberg.thread_fn
#print axioms VerificationMaster.Goldberg.thread_real
#print axioms VerificationMaster.Goldberg.read
#print axioms VerificationMaster.Goldberg.recursive
#print axioms VerificationMaster.Goldberg.cascade
#print axioms VerificationMaster.Goldberg.stamped_mem
#print axioms VerificationMaster.Goldberg.stamped_closed
#print axioms VerificationMaster.Goldberg.listing_fn
#print axioms VerificationMaster.Goldberg.relationOf_fn
#print axioms VerificationMaster.Goldberg.hc_product
#print axioms VerificationMaster.Goldberg.list_code
#print axioms VerificationMaster.Goldberg.chart_code
#print axioms VerificationMaster.Goldberg.Between.refl
#print axioms VerificationMaster.Goldberg.Between.trans
#print axioms VerificationMaster.Goldberg.region_fn
#print axioms VerificationMaster.Goldberg.claims_fn
#print axioms VerificationMaster.Goldberg.labels_fn
#print axioms VerificationMaster.Goldberg.between_pred
#print axioms VerificationMaster.Goldberg.recorded_account
#print axioms VerificationMaster.Goldberg.records_sound
#print axioms VerificationMaster.Goldberg.choices
#print axioms VerificationMaster.Goldberg.mem_strata
#print axioms VerificationMaster.Goldberg.Ledger.old
#print axioms VerificationMaster.Goldberg.Ledger.display
#print axioms VerificationMaster.Goldberg.Ledger.raised
#print axioms VerificationMaster.Goldberg.Chronicle.rule
#print axioms VerificationMaster.Goldberg.Ledger.build
#print axioms VerificationMaster.Goldberg.next_ordinal
#print axioms VerificationMaster.Goldberg.chronicle_old
#print axioms VerificationMaster.Goldberg.origin_old
#print axioms VerificationMaster.Goldberg.closed_game
#print axioms VerificationMaster.Goldberg.closed_game_relative
#print axioms VerificationMaster.Goldberg.local_test
#print axioms VerificationMaster.Goldberg.equality
#print axioms VerificationMaster.Goldberg.witness_bit
#print axioms VerificationMaster.Goldberg.gameRules_code
#print axioms VerificationMaster.Goldberg.directs_code
#print axioms VerificationMaster.Goldberg.Window.reading
#print axioms VerificationMaster.Goldberg.Window.power
#print axioms VerificationMaster.Goldberg.cofinalLists.issued
#print axioms VerificationMaster.Goldberg.roster_count
#print axioms VerificationMaster.Goldberg.label_list
#print axioms VerificationMaster.Goldberg.cofinalLists.candidate
#print axioms VerificationMaster.Goldberg.Arena.tower
#print axioms VerificationMaster.Goldberg.agreement
#print axioms VerificationMaster.Goldberg.agrees
#print axioms VerificationMaster.Goldberg.uniform_height
#print axioms VerificationMaster.Goldberg.deck_old
#print axioms VerificationMaster.Goldberg.file_entry
#print axioms VerificationMaster.Goldberg.ContinuousAt.smaller
#print axioms VerificationMaster.Goldberg.ContinuousAt.up
#print axioms VerificationMaster.Goldberg.nat_const
#print axioms VerificationMaster.Goldberg.NaturalAt.succ
#print axioms VerificationMaster.Goldberg.ContinuousAt.column
#print axioms VerificationMaster.Goldberg.read_digit
#print axioms VerificationMaster.Goldberg.grid_exists
#print axioms VerificationMaster.Goldberg.Grid.cell
#print axioms VerificationMaster.Goldberg.Grid.decode
#print axioms VerificationMaster.Goldberg.Grid.high
#print axioms VerificationMaster.Goldberg.firstSup_below
#print axioms VerificationMaster.Goldberg.common_bound
#print axioms VerificationMaster.Goldberg.Joined.realizes
#print axioms VerificationMaster.Goldberg.Joined.extends_piece
#print axioms VerificationMaster.Goldberg.Joined.tuple
#print axioms VerificationMaster.Goldberg.Joined.origins
#print axioms VerificationMaster.Goldberg.terrain_old
#print axioms VerificationMaster.Goldberg.dataSet_old
#print axioms VerificationMaster.Goldberg.least_reading_fn
#print axioms VerificationMaster.Goldberg.Growing.covers
#print axioms VerificationMaster.Goldberg.Growing.observed_at
#print axioms VerificationMaster.Goldberg.Growing.read
#print axioms VerificationMaster.Goldberg.single_image
#print axioms VerificationMaster.Goldberg.commonreal
#print axioms VerificationMaster.Goldberg.named_doublets
#print axioms VerificationMaster.Goldberg.FullBook.sample_closed
#print axioms VerificationMaster.Goldberg.FullBook.examine_sample
#print axioms VerificationMaster.Goldberg.composed_expression
#print axioms VerificationMaster.Goldberg.combined_iff
#print axioms VerificationMaster.Goldberg.conservation
#print axioms VerificationMaster.Goldberg.gap
#print axioms VerificationMaster.Goldberg.gaps_in
#print axioms VerificationMaster.Goldberg.reflects
#print axioms VerificationMaster.Goldberg.total
#print axioms VerificationMaster.Goldberg.compose
#print axioms VerificationMaster.Goldberg.Report.approach
#print axioms VerificationMaster.Goldberg.takes_of_markedCopies
#print axioms VerificationMaster.Goldberg.Takes.consistent
#print axioms VerificationMaster.Goldberg.ConsistentEntry.piece
#print axioms VerificationMaster.Goldberg.Takes.between
#print axioms VerificationMaster.Goldberg.hull_derived
#print axioms VerificationMaster.Goldberg.list_tables
#print axioms VerificationMaster.Goldberg.divide
#print axioms VerificationMaster.Goldberg.number_in
#print axioms VerificationMaster.Goldberg.number_fn
#print axioms VerificationMaster.Goldberg.piecewise_number
#print axioms VerificationMaster.Goldberg.NaturalAt.smaller
#print axioms VerificationMaster.Goldberg.countable
#print axioms VerificationMaster.Goldberg.first_long
#print axioms VerificationMaster.Goldberg.FirstLong.unique
#print axioms VerificationMaster.Goldberg.countable_segment
#print axioms VerificationMaster.Goldberg.below_frontier
#print axioms VerificationMaster.Goldberg.countable_indices
#print axioms VerificationMaster.Goldberg.hasParts_code
#print axioms VerificationMaster.Goldberg.hasParts_zf
#print axioms VerificationMaster.Goldberg.Window.parts
#print axioms VerificationMaster.Goldberg.productSet_code
#print axioms VerificationMaster.Goldberg.productSet_iff
#print axioms VerificationMaster.Goldberg.available_of_selector
#print axioms VerificationMaster.Goldberg.available_of_suslin
#print axioms VerificationMaster.Goldberg.available_relative
#print axioms VerificationMaster.Goldberg.defeat_project
#print axioms VerificationMaster.Goldberg.available_of_decoder
#print axioms VerificationMaster.Goldberg.decoder_relative
#print axioms VerificationMaster.Goldberg.edges_cross
#print axioms VerificationMaster.Goldberg.rank_eq
#print axioms VerificationMaster.Goldberg.layer_graph
#print axioms VerificationMaster.Goldberg.decoder_first
#print axioms VerificationMaster.Goldberg.decoder_layers
#print axioms VerificationMaster.Goldberg.defeat
#print axioms VerificationMaster.Goldberg.internal_defeat
#print axioms VerificationMaster.Goldberg.prev_index
#print axioms VerificationMaster.Goldberg.prepend_walk
#print axioms VerificationMaster.Goldberg.denseSlot_fn
#print axioms VerificationMaster.Goldberg.dense_fits
#print axioms VerificationMaster.Goldberg.Desk.adjoin
#print axioms VerificationMaster.Goldberg.Desk.range
#print axioms VerificationMaster.Goldberg.Desk.tuple
#print axioms VerificationMaster.Goldberg.Desk.frame
#print axioms VerificationMaster.Goldberg.Reading.unique
#print axioms VerificationMaster.Goldberg.Reading.transfers
#print axioms VerificationMaster.Goldberg.wrong_bit
#print axioms VerificationMaster.Goldberg.unequal
#print axioms VerificationMaster.Goldberg.Cross.pull
#print axioms VerificationMaster.Goldberg.ContinuousAt.col_k
#print axioms VerificationMaster.Goldberg.ContinuousAt.kid
#print axioms VerificationMaster.Goldberg.CoveredLevels.any
#print axioms VerificationMaster.Goldberg.CoveredLevels.ledger
#print axioms VerificationMaster.Goldberg.CoveredLevels.rest
#print axioms VerificationMaster.Goldberg.CoveredLevels.chronicle
#print axioms VerificationMaster.Goldberg.pack_edge
#print axioms VerificationMaster.Goldberg.front_scan
#print axioms VerificationMaster.Goldberg.row_fn
#print axioms VerificationMaster.Goldberg.markBits_fn
#print axioms VerificationMaster.Goldberg.stamp_fn
#print axioms VerificationMaster.Goldberg.erase_fn
#print axioms VerificationMaster.Goldberg.drift
#print axioms VerificationMaster.Goldberg.CoveredOrigins.levels
#print axioms VerificationMaster.Goldberg.CoveredOrigins.locate
#print axioms VerificationMaster.Goldberg.CoveredOrigins.graph
#print axioms VerificationMaster.Goldberg.CoveredOrigins.bare
#print axioms VerificationMaster.Goldberg.CoveredOrigins.origin
#print axioms VerificationMaster.Goldberg.relations
#print axioms VerificationMaster.Goldberg.run_pred
#print axioms VerificationMaster.Goldberg.replies
#print axioms VerificationMaster.Goldberg.Realizes.maps
#print axioms VerificationMaster.Goldberg.Desk.writes_rel
#print axioms VerificationMaster.Goldberg.index_zf
#print axioms VerificationMaster.Goldberg.index_hc
#print axioms VerificationMaster.Goldberg.Origin.frame_in
#print axioms VerificationMaster.Goldberg.Origin.writes_iff
#print axioms VerificationMaster.Goldberg.envelope
#print axioms VerificationMaster.Goldberg.marked
#print axioms VerificationMaster.Goldberg.erasure
#print axioms VerificationMaster.Goldberg.playing
#print axioms VerificationMaster.Goldberg.mixed_game
#print axioms VerificationMaster.Goldberg.examine_sound
#print axioms VerificationMaster.Goldberg.moves_sound
#print axioms VerificationMaster.Goldberg.defined_iff
#print axioms VerificationMaster.Goldberg.defined_unique
#print axioms VerificationMaster.Goldberg.by_code
#print axioms VerificationMaster.Goldberg.Passage.defined
#print axioms VerificationMaster.Goldberg.Passage.defines
#print axioms VerificationMaster.Goldberg.Origin.anchor_line
#print axioms VerificationMaster.Goldberg.line_satisfies
#print axioms VerificationMaster.Goldberg.Origin.speaks
#print axioms VerificationMaster.Goldberg.advance_fn
#print axioms VerificationMaster.Goldberg.advance_agree
#print axioms VerificationMaster.Goldberg.first_reply
#print axioms VerificationMaster.Goldberg.advance_typed
#print axioms VerificationMaster.Goldberg.constant_at
#print axioms VerificationMaster.Goldberg.DecideOn.choose
#print axioms VerificationMaster.Goldberg.repair_test
#print axioms VerificationMaster.Goldberg.repaired_test
#print axioms VerificationMaster.Goldberg.faults
#print axioms VerificationMaster.Goldberg.fails_iff
#print axioms VerificationMaster.Goldberg.fiber_at
#print axioms VerificationMaster.Goldberg.fiber_closed
#print axioms VerificationMaster.Goldberg.chosen_fn
#print axioms VerificationMaster.Goldberg.chosen_at
#print axioms VerificationMaster.Goldberg.limit_old
#print axioms VerificationMaster.Goldberg.limit_ord
#print axioms VerificationMaster.Goldberg.in_limit
#print axioms VerificationMaster.Goldberg.aleph_base
#print axioms VerificationMaster.Goldberg.below_limit
#print axioms VerificationMaster.Goldberg.tuple_bind
#print axioms VerificationMaster.Goldberg.TableHome.finite
#print axioms VerificationMaster.Goldberg.TableHome.functions
#print axioms VerificationMaster.Goldberg.TableHome.ascend
#print axioms VerificationMaster.Goldberg.hasHome_code
#print axioms VerificationMaster.Goldberg.hasHome_zf
#print axioms VerificationMaster.Goldberg.hasHome.home
#print axioms VerificationMaster.Goldberg.indexedBy_code
#print axioms VerificationMaster.Goldberg.Grid.encodes
#print axioms VerificationMaster.Goldberg.Grid.uniqueLabel
#print axioms VerificationMaster.Goldberg.stop_reached
#print axioms VerificationMaster.Goldberg.reached_step
#print axioms VerificationMaster.Goldberg.reached_old
#print axioms VerificationMaster.Goldberg.finite_disjunction
#print axioms VerificationMaster.Goldberg.finite_expression
#print axioms VerificationMaster.Goldberg.range_def
#print axioms VerificationMaster.Goldberg.twos_in_stage
#print axioms VerificationMaster.Goldberg.hc_old
#print axioms VerificationMaster.Goldberg.hc_func
#print axioms VerificationMaster.Goldberg.hc_functions
#print axioms VerificationMaster.Goldberg.hc_of_table
#print axioms VerificationMaster.Goldberg.table_down
#print axioms VerificationMaster.Goldberg.table_up
#print axioms VerificationMaster.Goldberg.first_base
#print axioms VerificationMaster.Goldberg.from_first_fits
#print axioms VerificationMaster.Goldberg.entry_code
#print axioms VerificationMaster.Goldberg.first_code
#print axioms VerificationMaster.Goldberg.check_origin_code
#print axioms VerificationMaster.Goldberg.check_origin_iff
#print axioms VerificationMaster.Goldberg.firstCode_rel
#print axioms VerificationMaster.Goldberg.firstCode_iff
#print axioms VerificationMaster.Goldberg.firstCode_at
#print axioms VerificationMaster.Goldberg.appears_rel
#print axioms VerificationMaster.Goldberg.appears_iff
#print axioms VerificationMaster.Goldberg.rank_lower
#print axioms VerificationMaster.Goldberg.rank_length
#print axioms VerificationMaster.Goldberg.rank_projects
#print axioms VerificationMaster.Goldberg.first_presentation
#print axioms VerificationMaster.Goldberg.early_reflection
#print axioms VerificationMaster.Goldberg.omega_before
#print axioms VerificationMaster.Goldberg.Origin.ranked_scores
#print axioms VerificationMaster.Goldberg.first_ranked
#print axioms VerificationMaster.Goldberg.first_bounded
#print axioms VerificationMaster.Goldberg.first_segment
#print axioms VerificationMaster.Goldberg.firstSup_old
#print axioms VerificationMaster.Goldberg.firstSup_mem
#print axioms VerificationMaster.Goldberg.firstSup_ord
#print axioms VerificationMaster.Goldberg.resultAt_fn
#print axioms VerificationMaster.Goldberg.resultAt_onto
#print axioms VerificationMaster.Goldberg.CollectionOf.unique
#print axioms VerificationMaster.Goldberg.fuse
#print axioms VerificationMaster.Goldberg.first_witness
#print axioms VerificationMaster.Goldberg.batch_codes
#print axioms VerificationMaster.Goldberg.first_lists
#print axioms VerificationMaster.Goldberg.first_fits
#print axioms VerificationMaster.Goldberg.Passage.real_back
#print axioms VerificationMaster.Goldberg.Passage.hit_omega
#print axioms VerificationMaster.Goldberg.Passage.reflect_real
#print axioms VerificationMaster.Goldberg.Passage.reflect_name
#print axioms VerificationMaster.Goldberg.Passage.omega
#print axioms VerificationMaster.Goldberg.Passage.natural
#print axioms VerificationMaster.Goldberg.Passage.real
#print axioms VerificationMaster.Goldberg.Reading.flag
#print axioms VerificationMaster.Goldberg.Reading.table
#print axioms VerificationMaster.Goldberg.index_delay
#print axioms VerificationMaster.Goldberg.fork_mono
#print axioms VerificationMaster.Goldberg.fork_agree
#print axioms VerificationMaster.Goldberg.fork_fn
#print axioms VerificationMaster.Goldberg.fork_valid
#print axioms VerificationMaster.Goldberg.fork_lip
#print axioms VerificationMaster.Goldberg.snapshot_fn
#print axioms VerificationMaster.Goldberg.frame_fn
#print axioms VerificationMaster.Goldberg.snapshot_real
#print axioms VerificationMaster.Goldberg.snapshot_at
#print axioms VerificationMaster.Goldberg.snapshot_inj
#print axioms VerificationMaster.Goldberg.recover
#print axioms VerificationMaster.Goldberg.first_unranked
#print axioms VerificationMaster.Goldberg.LimitBase.hart_below
#print axioms VerificationMaster.Goldberg.LimitBase.initial
#print axioms VerificationMaster.Goldberg.LimitBase.uncountable_cofinality
#print axioms VerificationMaster.Goldberg.decoder_directs
#print axioms VerificationMaster.Goldberg.actualParts_code
#print axioms VerificationMaster.Goldberg.actualParts_zf
#print axioms VerificationMaster.Goldberg.Window.parts_eq
#print axioms VerificationMaster.Goldberg.Reading.congr
#print axioms VerificationMaster.Goldberg.Joined.book
#print axioms VerificationMaster.Goldberg.duel_pred
#print axioms VerificationMaster.Goldberg.against_infinite
#print axioms VerificationMaster.Goldberg.game_order
#print axioms VerificationMaster.Goldberg.game_le
#print axioms VerificationMaster.Goldberg.named_from_two
#print axioms VerificationMaster.Goldberg.named_pair
#print axioms VerificationMaster.Goldberg.named_two
#print axioms VerificationMaster.Goldberg.named_subset
#print axioms VerificationMaster.Goldberg.named_level
#print axioms VerificationMaster.Goldberg.Gloss.points
#print axioms VerificationMaster.Goldberg.Gloss.coincide
#print axioms VerificationMaster.Goldberg.Gloss.faithful
#print axioms VerificationMaster.Goldberg.Gloss.member
#print axioms VerificationMaster.Goldberg.Gloss.semantics
#print axioms VerificationMaster.Goldberg.Gloss.bridge
#print axioms VerificationMaster.Goldberg.Assembled.enlarge
#print axioms VerificationMaster.Goldberg.Growing.twin
#print axioms VerificationMaster.Goldberg.Growing.glue
#print axioms VerificationMaster.Goldberg.draw_fn
#print axioms VerificationMaster.Goldberg.lex_unique
#print axioms VerificationMaster.Goldberg.grid_cover
#print axioms VerificationMaster.Goldberg.display
#print axioms VerificationMaster.Goldberg.ht_ex
#print axioms VerificationMaster.Goldberg.ht_all
#print axioms VerificationMaster.Goldberg.ht_by_mem
#print axioms VerificationMaster.Goldberg.ht_two
#print axioms VerificationMaster.Goldberg.ht_pair
#print axioms VerificationMaster.Goldberg.ht_union
#print axioms VerificationMaster.Goldberg.hc_definition
#print axioms VerificationMaster.Goldberg.hc_express
#print axioms VerificationMaster.Goldberg.ht_defines
#print axioms VerificationMaster.Goldberg.ht_ev
#print axioms VerificationMaster.Goldberg.ht_left
#print axioms VerificationMaster.Goldberg.ht_right
#print axioms VerificationMaster.Goldberg.ht_product
#print axioms VerificationMaster.Goldberg.ht_roster
#print axioms VerificationMaster.Goldberg.stitch_digits
#print axioms VerificationMaster.Goldberg.ht_stitch
#print axioms VerificationMaster.Goldberg.ht_closed
#print axioms VerificationMaster.Goldberg.validList_iff
#print axioms VerificationMaster.Goldberg.ht_body
#print axioms VerificationMaster.Goldberg.ht_index
#print axioms VerificationMaster.Goldberg.ht_col
#print axioms VerificationMaster.Goldberg.ht_copies
#print axioms VerificationMaster.Goldberg.ht_preserves
#print axioms VerificationMaster.Goldberg.ambient_rel
#print axioms VerificationMaster.Goldberg.ht_sep
#print axioms VerificationMaster.Goldberg.unpack_input
#print axioms VerificationMaster.Goldberg.hc_trial
#print axioms VerificationMaster.Goldberg.empty_lt_hart
#print axioms VerificationMaster.Goldberg.zero_length
#print axioms VerificationMaster.Goldberg.realize_length
#print axioms VerificationMaster.Goldberg.hart_cover
#print axioms VerificationMaster.Goldberg.fenced_code
#print axioms VerificationMaster.Goldberg.fenced_zf
#print axioms VerificationMaster.Goldberg.Window.no_emb
#print axioms VerificationMaster.Goldberg.bounded_hart
#print axioms VerificationMaster.Goldberg.hc_term
#print axioms VerificationMaster.Goldberg.hc_unions
#print axioms VerificationMaster.Goldberg.hc_table
#print axioms VerificationMaster.Goldberg.test_zf
#print axioms VerificationMaster.Goldberg.test_hc
#print axioms VerificationMaster.Goldberg.shape_code
#print axioms VerificationMaster.Goldberg.shape_iff
#print axioms VerificationMaster.Goldberg.recipe_code
#print axioms VerificationMaster.Goldberg.recipe_iff
#print axioms VerificationMaster.Goldberg.localHit_code
#print axioms VerificationMaster.Goldberg.Window.localHit_iff
#print axioms VerificationMaster.Goldberg.recognized_code
#print axioms VerificationMaster.Goldberg.Window.recognized_iff
#print axioms VerificationMaster.Goldberg.same_bit
#print axioms VerificationMaster.Goldberg.hull_table
#print axioms VerificationMaster.Goldberg.marker_code
#print axioms VerificationMaster.Goldberg.Desk.detected_iff
#print axioms VerificationMaster.Goldberg.Desk.structured
#print axioms VerificationMaster.Goldberg.Desk.detects
#print axioms VerificationMaster.Goldberg.NamesOne.identical
#print axioms VerificationMaster.Goldberg.alone_iff
#print axioms VerificationMaster.Goldberg.Passage.preserves_name
#print axioms VerificationMaster.Goldberg.InputAt.shift
#print axioms VerificationMaster.Goldberg.InputAt.in_hc
#print axioms VerificationMaster.Goldberg.InputAt.coded
#print axioms VerificationMaster.Goldberg.InputAt.binary
#print axioms VerificationMaster.Goldberg.inscribed_code
#print axioms VerificationMaster.Goldberg.Window.inscribed_iff
#print axioms VerificationMaster.Goldberg.pinnedArgs_code
#print axioms VerificationMaster.Goldberg.Grid.address_rel
#print axioms VerificationMaster.Goldberg.Grid.index_fn
#print axioms VerificationMaster.Goldberg.Grid.listing
#print axioms VerificationMaster.Goldberg.marked_code
#print axioms VerificationMaster.Goldberg.marked_iff_named
#print axioms VerificationMaster.Goldberg.namable_old
#print axioms VerificationMaster.Goldberg.Accessible.truth
#print axioms VerificationMaster.Goldberg.hereditary_image
#print axioms VerificationMaster.Goldberg.hereditary_truth
#print axioms VerificationMaster.Goldberg.Desk.accepts_rel
#print axioms VerificationMaster.Goldberg.Desk.accepts_zf
#print axioms VerificationMaster.Goldberg.Desk.interpret
#print axioms VerificationMaster.Goldberg.append_term
#print axioms VerificationMaster.Goldberg.readsName_rel
#print axioms VerificationMaster.Goldberg.tupleOf_rel
#print axioms VerificationMaster.Goldberg.viaKey_rel
#print axioms VerificationMaster.Goldberg.ordinalRank_fn
#print axioms VerificationMaster.Goldberg.levels_filled
#print axioms VerificationMaster.Goldberg.FullBook.rank_small
#print axioms VerificationMaster.Goldberg.FullBook.weights
#print axioms VerificationMaster.Goldberg.proper_with_labels
#print axioms VerificationMaster.Goldberg.record_exists
#print axioms VerificationMaster.Goldberg.script_last
#print axioms VerificationMaster.Goldberg.readsName_iff
#print axioms VerificationMaster.Goldberg.Window.secondLaw_iff
#print axioms VerificationMaster.Goldberg.adjoinLaw_iff
#print axioms VerificationMaster.Goldberg.first_pred
#print axioms VerificationMaster.Goldberg.remove_extra
#print axioms VerificationMaster.Goldberg.stamped_iff
#print axioms VerificationMaster.Goldberg.stamped_old
#print axioms VerificationMaster.Goldberg.bottom_test
#print axioms VerificationMaster.Goldberg.proper_test
#print axioms VerificationMaster.Goldberg.down_witness
#print axioms VerificationMaster.Goldberg.type_fn
#print axioms VerificationMaster.Goldberg.has_chart
#print axioms VerificationMaster.Goldberg.chart_eq
#print axioms VerificationMaster.Goldberg.length_exact
#print axioms VerificationMaster.Goldberg.length_nonempty
#print axioms VerificationMaster.Goldberg.void_type
#print axioms VerificationMaster.Goldberg.lex_order
#print axioms VerificationMaster.Goldberg.lex_lt
#print axioms VerificationMaster.Goldberg.score_term
#print axioms VerificationMaster.Goldberg.number_fun
#print axioms VerificationMaster.Goldberg.lex_old
#print axioms VerificationMaster.Goldberg.lex_step
#print axioms VerificationMaster.Goldberg.both_coords
#print axioms VerificationMaster.Goldberg.lex_total
#print axioms VerificationMaster.Goldberg.lex_trans
#print axioms VerificationMaster.Goldberg.lex_ordered
#print axioms VerificationMaster.Goldberg.line_edge
#print axioms VerificationMaster.Goldberg.line_fn
#print axioms VerificationMaster.Goldberg.earlier_trans
#print axioms VerificationMaster.Goldberg.earlier_split
#print axioms VerificationMaster.Goldberg.earlier_left
#print axioms VerificationMaster.Goldberg.earlier_right
#print axioms VerificationMaster.Goldberg.cut_answer
#print axioms VerificationMaster.Goldberg.next_safe
#print axioms VerificationMaster.Goldberg.graph_at
#print axioms VerificationMaster.Goldberg.graph_lip
#print axioms VerificationMaster.Goldberg.graph_delay
#print axioms VerificationMaster.Goldberg.dichotomy
#print axioms VerificationMaster.Goldberg.list_fn
#print axioms VerificationMaster.Goldberg.list_small
#print axioms VerificationMaster.Goldberg.join_three
#print axioms VerificationMaster.Goldberg.list_onto
#print axioms VerificationMaster.Goldberg.DecideOn.equiv
#print axioms VerificationMaster.Goldberg.Accessible.subnatural
#print axioms VerificationMaster.Goldberg.Accessible.literal
#print axioms VerificationMaster.Goldberg.localWord_code
#print axioms VerificationMaster.Goldberg.Window.word
#print axioms VerificationMaster.Goldberg.localDoc_code
#print axioms VerificationMaster.Goldberg.Window.doc
#print axioms VerificationMaster.Goldberg.listsFrame_code
#print axioms VerificationMaster.Goldberg.localName_code
#print axioms VerificationMaster.Goldberg.Over.minute
#print axioms VerificationMaster.Goldberg.Over.read
#print axioms VerificationMaster.Goldberg.Over.test
#print axioms VerificationMaster.Goldberg.Over.entry
#print axioms VerificationMaster.Goldberg.Over.realize
#print axioms VerificationMaster.Goldberg.DecideOn.iff
#print axioms VerificationMaster.Goldberg.DecideOn.neg
#print axioms VerificationMaster.Goldberg.DecideOn.and
#print axioms VerificationMaster.Goldberg.DecideOn.or
#print axioms VerificationMaster.Goldberg.DecideOn.imp
#print axioms VerificationMaster.Goldberg.decide_eq
#print axioms VerificationMaster.Goldberg.decide_some
#print axioms VerificationMaster.Goldberg.decide_all
#print axioms VerificationMaster.Goldberg.num_some
#print axioms VerificationMaster.Goldberg.num_all
#print axioms VerificationMaster.Goldberg.line_expr
#print axioms VerificationMaster.Goldberg.line_iff
#print axioms VerificationMaster.Goldberg.markReal
#print axioms VerificationMaster.Goldberg.Takes.mark
#print axioms VerificationMaster.Goldberg.nonzero_index
#print axioms VerificationMaster.Goldberg.constant_real
#print axioms VerificationMaster.Goldberg.zero_index
#print axioms VerificationMaster.Goldberg.first_steady
#print axioms VerificationMaster.Goldberg.index_nat
#print axioms VerificationMaster.Goldberg.down_sound
#print axioms VerificationMaster.Goldberg.less_height
#print axioms VerificationMaster.Goldberg.embeds_test
#print axioms VerificationMaster.Goldberg.height_test
#print axioms VerificationMaster.Goldberg.Joined.actual_param
#print axioms VerificationMaster.Goldberg.Joined.actual_seed
#print axioms VerificationMaster.Goldberg.Joined.reading
#print axioms VerificationMaster.Goldberg.mixed_truth
#print axioms VerificationMaster.Goldberg.mixed_predicate
#print axioms VerificationMaster.Goldberg.hc_project
#print axioms VerificationMaster.Goldberg.tapeFields_tape
#print axioms VerificationMaster.Goldberg.tapeFields_cont
#print axioms VerificationMaster.Goldberg.hc_game
#print axioms VerificationMaster.Goldberg.hasBoard_code
#print axioms VerificationMaster.Goldberg.board_zf
#print axioms VerificationMaster.Goldberg.Window.position_eq
#print axioms VerificationMaster.Goldberg.Window.strategy_in
#print axioms VerificationMaster.Goldberg.Window.play_in
#print axioms VerificationMaster.Goldberg.moveAddress_iff
#print axioms VerificationMaster.Goldberg.move_unique
#print axioms VerificationMaster.Goldberg.moveNumber_fn
#print axioms VerificationMaster.Goldberg.move_number
#print axioms VerificationMaster.Goldberg.play_box_small
#print axioms VerificationMaster.Goldberg.playsFor_code
#print axioms VerificationMaster.Goldberg.restricted_position
#print axioms VerificationMaster.Goldberg.restricted_exact
#print axioms VerificationMaster.Goldberg.Window.plays_iff
#print axioms VerificationMaster.Goldberg.atRound_code
#print axioms VerificationMaster.Goldberg.Window.round
#print axioms VerificationMaster.Goldberg.Window.turn_iff
#print axioms VerificationMaster.Goldberg.digitSide_code
#print axioms VerificationMaster.Goldberg.Window.side_iff
#print axioms VerificationMaster.Goldberg.write_fn
#print axioms VerificationMaster.Goldberg.write_eq
#print axioms VerificationMaster.Goldberg.old
#print axioms VerificationMaster.Goldberg.graph_iff
#print axioms VerificationMaster.Goldberg.results
#print axioms VerificationMaster.Goldberg.addressFor_code
#print axioms VerificationMaster.Goldberg.Grid.at_most_one
#print axioms VerificationMaster.Goldberg.Grid.locate
#print axioms VerificationMaster.Goldberg.stack_in
#print axioms VerificationMaster.Goldberg.fetch_code
#print axioms VerificationMaster.Goldberg.fetch_iff
#print axioms VerificationMaster.Goldberg.fetch_marked
#print axioms VerificationMaster.Goldberg.codec_old
#print axioms VerificationMaster.Goldberg.hull_eval
#print axioms VerificationMaster.Goldberg.hull_preimage
#print axioms VerificationMaster.Goldberg.hull_closed_names
#print axioms VerificationMaster.Goldberg.Origin.condense
#print axioms VerificationMaster.Goldberg.Passage.fix_named
#print axioms VerificationMaster.Goldberg.Origin.named_old
#print axioms VerificationMaster.Goldberg.Origin.all_named
#print axioms VerificationMaster.Goldberg.Origin.supply_fixed
#print axioms VerificationMaster.Goldberg.Origin.via
#print axioms VerificationMaster.Goldberg.named_mono
#print axioms VerificationMaster.Goldberg.namable_iff
#print axioms VerificationMaster.Goldberg.named_hull
#print axioms VerificationMaster.Goldberg.Supplies.tuple
#print axioms VerificationMaster.Goldberg.decodeName_fn
#print axioms VerificationMaster.Goldberg.decodeNamed
#print axioms VerificationMaster.Goldberg.named_base
#print axioms VerificationMaster.Goldberg.named_lift
#print axioms VerificationMaster.Goldberg.named_and
#print axioms VerificationMaster.Goldberg.named_neg
#print axioms VerificationMaster.Goldberg.named_ex
#print axioms VerificationMaster.Goldberg.named_formula
#print axioms VerificationMaster.Goldberg.named_pins
#print axioms VerificationMaster.Goldberg.named_instance
#print axioms VerificationMaster.Goldberg.infinite_walk
#print axioms VerificationMaster.Goldberg.no_path
#print axioms VerificationMaster.Goldberg.point_marker
#print axioms VerificationMaster.Goldberg.some_number
#print axioms VerificationMaster.Goldberg.all_numbers
#print axioms VerificationMaster.Goldberg.box_typed
#print axioms VerificationMaster.Goldberg.box_name
#print axioms VerificationMaster.Goldberg.names_cover
#print axioms VerificationMaster.Goldberg.box_order
#print axioms VerificationMaster.Goldberg.width_nat
#print axioms VerificationMaster.Goldberg.view_real
#print axioms VerificationMaster.Goldberg.tune
#print axioms VerificationMaster.Goldberg.gaps_fn
#print axioms VerificationMaster.Goldberg.notes_fn
#print axioms VerificationMaster.Goldberg.port_test
#print axioms VerificationMaster.Goldberg.observed_set
#print axioms VerificationMaster.Goldberg.ReadingLaws.left
#print axioms VerificationMaster.Goldberg.ReadingLaws.right
#print axioms VerificationMaster.Goldberg.ReadingLaws.complete
#print axioms VerificationMaster.Goldberg.formula_expression
#print axioms VerificationMaster.Goldberg.finite_conjunction
#print axioms VerificationMaster.Goldberg.open_tuple
#print axioms VerificationMaster.Goldberg.eq_rep
#print axioms VerificationMaster.Goldberg.ContinuousAt.linked
#print axioms VerificationMaster.Goldberg.answers
#print axioms VerificationMaster.Goldberg.score_fn
#print axioms VerificationMaster.Goldberg.Order.mark
#print axioms VerificationMaster.Goldberg.Order.lower
#print axioms VerificationMaster.Goldberg.Order.prior
#print axioms VerificationMaster.Goldberg.Order.le
#print axioms VerificationMaster.Goldberg.Order.exact_lt
#print axioms VerificationMaster.Goldberg.Order.ordinal
#print axioms VerificationMaster.Goldberg.bottom_iff
#print axioms VerificationMaster.Goldberg.chartBound_code
#print axioms VerificationMaster.Goldberg.chartBound_zf
#print axioms VerificationMaster.Goldberg.Window.chart_bound
#print axioms VerificationMaster.Goldberg.order_of_proper
#print axioms VerificationMaster.Goldberg.proper_of_values
#print axioms VerificationMaster.Goldberg.Order.old
#print axioms VerificationMaster.Goldberg.Order.value
#print axioms VerificationMaster.Goldberg.Order.bound_length
#print axioms VerificationMaster.Goldberg.Order.score_unique
#print axioms VerificationMaster.Goldberg.Origin.cover_scores
#print axioms VerificationMaster.Goldberg.pointAt_code
#print axioms VerificationMaster.Goldberg.Window.point_iff
#print axioms VerificationMaster.Goldberg.Window.col
#print axioms VerificationMaster.Goldberg.Origin.top
#print axioms VerificationMaster.Goldberg.Origin.first
#print axioms VerificationMaster.Goldberg.Origin.identical
#print axioms VerificationMaster.Goldberg.Passage.rooted
#print axioms VerificationMaster.Goldberg.Over.enters
#print axioms VerificationMaster.Goldberg.Origin.cover
#print axioms VerificationMaster.Goldberg.Origin.small
#print axioms VerificationMaster.Goldberg.cantor_transitive
#print axioms VerificationMaster.Goldberg.Origin.below
#print axioms VerificationMaster.Goldberg.Passage.origin_down
#print axioms VerificationMaster.Goldberg.Origin.stage_values
#print axioms VerificationMaster.Goldberg.Origin.augmented_names
#print axioms VerificationMaster.Goldberg.Origin.name_hull
#print axioms VerificationMaster.Goldberg.parameterCode.carry
#print axioms VerificationMaster.Goldberg.parameter_reflection
#print axioms VerificationMaster.Goldberg.first_step
#print axioms VerificationMaster.Goldberg.arg_cont
#print axioms VerificationMaster.Goldberg.param_cont
#print axioms VerificationMaster.Goldberg.extend_pos
#print axioms VerificationMaster.Goldberg.ContinuousAt.shift
#print axioms VerificationMaster.Goldberg.Positive.split
#print axioms VerificationMaster.Goldberg.bind
#print axioms VerificationMaster.Goldberg.some_real
#print axioms VerificationMaster.Goldberg.all_real
#print axioms VerificationMaster.Goldberg.bit_nat
#print axioms VerificationMaster.Goldberg.follow_at
#print axioms VerificationMaster.Goldberg.path_unique
#print axioms VerificationMaster.Goldberg.walk_pred
#print axioms VerificationMaster.Goldberg.miss_pred
#print axioms VerificationMaster.Goldberg.Between.compat
#print axioms VerificationMaster.Goldberg.Lineage.through
#print axioms VerificationMaster.Goldberg.Lineage.on_path
#print axioms VerificationMaster.Goldberg.parallel_regions
#print axioms VerificationMaster.Goldberg.script_pred
#print axioms VerificationMaster.Goldberg.connect
#print axioms VerificationMaster.Goldberg.FullBook.cofinal
#print axioms VerificationMaster.Goldberg.FullBook.plays
#print axioms VerificationMaster.Goldberg.pulled_old
#print axioms VerificationMaster.Goldberg.pulled_onto
#print axioms VerificationMaster.Goldberg.erase_mem
#print axioms VerificationMaster.Goldberg.pulls
#print axioms VerificationMaster.Goldberg.samples
#print axioms VerificationMaster.Goldberg.priority_code
#print axioms VerificationMaster.Goldberg.Window.precedes
#print axioms VerificationMaster.Goldberg.priority_iff
#print axioms VerificationMaster.Goldberg.lead_code
#print axioms VerificationMaster.Goldberg.precedes_tree
#print axioms VerificationMaster.Goldberg.record_earlier
#print axioms VerificationMaster.Goldberg.ticket_order
#print axioms VerificationMaster.Goldberg.desk_tm
#print axioms VerificationMaster.Goldberg.desk_old
#print axioms VerificationMaster.Goldberg.pay_at
#print axioms VerificationMaster.Goldberg.rating
#print axioms VerificationMaster.Goldberg.primitives_code
#print axioms VerificationMaster.Goldberg.instruction_code
#print axioms VerificationMaster.Goldberg.scripted_code
#print axioms VerificationMaster.Goldberg.documents_code
#print axioms VerificationMaster.Goldberg.Window.documents_iff
#print axioms VerificationMaster.Goldberg.lip_comp
#print axioms VerificationMaster.Goldberg.progress
#print axioms VerificationMaster.Goldberg.raise_labels
#print axioms VerificationMaster.Goldberg.natural_bound
#print axioms VerificationMaster.Goldberg.Project.bound
#print axioms VerificationMaster.Goldberg.common_labels
#print axioms VerificationMaster.Goldberg.Project.iff
#print axioms VerificationMaster.Goldberg.Positive.iff
#print axioms VerificationMaster.Goldberg.Positive.or
#print axioms VerificationMaster.Goldberg.Project.exists_real
#print axioms VerificationMaster.Goldberg.Project.all_real
#print axioms VerificationMaster.Goldberg.top
#print axioms VerificationMaster.Goldberg.column_code
#print axioms VerificationMaster.Goldberg.column_iff
#print axioms VerificationMaster.Goldberg.unpacks
#print axioms VerificationMaster.Goldberg.data_mem
#print axioms VerificationMaster.Goldberg.data_prefix
#print axioms VerificationMaster.Goldberg.clusters_lim
#print axioms VerificationMaster.Goldberg.next_bound
#print axioms VerificationMaster.Goldberg.forall_cover
#print axioms VerificationMaster.Goldberg.exists_cover
#print axioms VerificationMaster.Goldberg.triple_law
#print axioms VerificationMaster.Goldberg.law_test
#print axioms VerificationMaster.Goldberg.dual_pred
#print axioms VerificationMaster.Goldberg.support_pred
#print axioms VerificationMaster.Goldberg.numeral_exp
#print axioms VerificationMaster.Goldberg.rawHit_iff
#print axioms VerificationMaster.Goldberg.rawPair_iff
#print axioms VerificationMaster.Goldberg.rawEval_iff
#print axioms VerificationMaster.Goldberg.rawEval_code
#print axioms VerificationMaster.Goldberg.five_code
#print axioms VerificationMaster.Goldberg.Window.five_iff
#print axioms VerificationMaster.Goldberg.Over.realize_subset
#print axioms VerificationMaster.Goldberg.CoveredLevels.pair
#print axioms VerificationMaster.Goldberg.read_route
#print axioms VerificationMaster.Goldberg.decoder_onto
#print axioms VerificationMaster.Goldberg.Passage.read_down
#print axioms VerificationMaster.Goldberg.ReadingLaws.onto
#print axioms VerificationMaster.Goldberg.ReadingLaws.sub
#print axioms VerificationMaster.Goldberg.facts_old
#print axioms VerificationMaster.Goldberg.facts_iff
#print axioms VerificationMaster.Goldberg.Origin.full_book
#print axioms VerificationMaster.Goldberg.real_book
#print axioms VerificationMaster.Goldberg.Window.fetch_args
#print axioms VerificationMaster.Goldberg.pin_arguments
#print axioms VerificationMaster.Goldberg.Early.bound_args
#print axioms VerificationMaster.Goldberg.boundedArgs.pinned
#print axioms VerificationMaster.Goldberg.query_fn
#print axioms VerificationMaster.Goldberg.query_old
#print axioms VerificationMaster.Goldberg.query_func
#print axioms VerificationMaster.Goldberg.query_onto
#print axioms VerificationMaster.Goldberg.listHas_code
#print axioms VerificationMaster.Goldberg.Window.onCol
#print axioms VerificationMaster.Goldberg.Window.listHas_iff
#print axioms VerificationMaster.Goldberg.Origin.indicated
#print axioms VerificationMaster.Goldberg.Origin.global_reading
#print axioms VerificationMaster.Goldberg.mark_of_good
#print axioms VerificationMaster.Goldberg.interpret
#print axioms VerificationMaster.Goldberg.Assembled.interpreted
#print axioms VerificationMaster.Goldberg.current_entry
#print axioms VerificationMaster.Goldberg.records_grow
#print axioms VerificationMaster.Goldberg.records_cover
#print axioms VerificationMaster.Goldberg.IndexBook.blank
#print axioms VerificationMaster.Goldberg.IndexBook.desk
#print axioms VerificationMaster.Goldberg.IndexBook.decoder
#print axioms VerificationMaster.Goldberg.IndexBook.onto
#print axioms VerificationMaster.Goldberg.Succeeds.start
#print axioms VerificationMaster.Goldberg.reflects_first
#print axioms VerificationMaster.Goldberg.testVector
#print axioms VerificationMaster.Goldberg.checkTest_code
#print axioms VerificationMaster.Goldberg.first_reflect
#print axioms VerificationMaster.Goldberg.first_small
#print axioms VerificationMaster.Goldberg.first_thin
#print axioms VerificationMaster.Goldberg.Window.reply_iff
#print axioms VerificationMaster.Goldberg.comesBefore_iff
#print axioms VerificationMaster.Goldberg.secondLaw_code
#print axioms VerificationMaster.Goldberg.remaining
#print axioms VerificationMaster.Goldberg.residual
#print axioms VerificationMaster.Goldberg.Project.restrict
#print axioms VerificationMaster.Goldberg.identity_real
#print axioms VerificationMaster.Goldberg.Positive.and
#print axioms VerificationMaster.Goldberg.On.iff
#print axioms VerificationMaster.Goldberg.On.and
#print axioms VerificationMaster.Goldberg.On.or
#print axioms VerificationMaster.Goldberg.Over.return_level
#print axioms VerificationMaster.Goldberg.Over.chronicle_down
#print axioms VerificationMaster.Goldberg.exists_code
#print axioms VerificationMaster.Goldberg.Passage.subset_exists
#print axioms VerificationMaster.Goldberg.found_code
#print axioms VerificationMaster.Goldberg.Over.recover_subset
#print axioms VerificationMaster.Goldberg.Passage.fixed_part
#print axioms VerificationMaster.Goldberg.Passage.fills
#print axioms VerificationMaster.Goldberg.Passage.down_same_seed
#print axioms VerificationMaster.Goldberg.recorded_fn
#print axioms VerificationMaster.Goldberg.entry_region
#print axioms VerificationMaster.Goldberg.entry_claims
#print axioms VerificationMaster.Goldberg.entry_labels
#print axioms VerificationMaster.Goldberg.ConsistentAt.read
#print axioms VerificationMaster.Goldberg.interpreted.small
#print axioms VerificationMaster.Goldberg.account_examine
#print axioms VerificationMaster.Goldberg.NaturalAt.up
#print axioms VerificationMaster.Goldberg.NaturalAt.real
#print axioms VerificationMaster.Goldberg.leaf_test
#print axioms VerificationMaster.Goldberg.route_test
#print axioms VerificationMaster.Goldberg.read_test
#print axioms VerificationMaster.Goldberg.decodable
#print axioms VerificationMaster.Goldberg.cut_ranked
#print axioms VerificationMaster.Goldberg.cut_ranked_relative
#print axioms VerificationMaster.Goldberg.Window.derive
#print axioms VerificationMaster.Goldberg.allRows_code
#print axioms VerificationMaster.Goldberg.allRows_zf
#print axioms VerificationMaster.Goldberg.allRules_code
#print axioms VerificationMaster.Goldberg.allRules_zf
#print axioms VerificationMaster.Goldberg.allExtractions_code
#print axioms VerificationMaster.Goldberg.allExtractions_zf
#print axioms VerificationMaster.Goldberg.survives_old
#print axioms VerificationMaster.Goldberg.survives_greatest
#print axioms VerificationMaster.Goldberg.survives_step
#print axioms VerificationMaster.Goldberg.passing_old
#print axioms VerificationMaster.Goldberg.Report.preserve
#print axioms VerificationMaster.Goldberg.FullBook.sample
#print axioms VerificationMaster.Goldberg.FullBook.restrict
#print axioms VerificationMaster.Goldberg.FullBook.examine_cofinal
#print axioms VerificationMaster.Goldberg.FullBook.examine_issued
#print axioms VerificationMaster.Goldberg.examine_book
#print axioms VerificationMaster.Goldberg.dense
#print axioms VerificationMaster.Goldberg.plug_mem
#print axioms VerificationMaster.Goldberg.plug_bit
#print axioms VerificationMaster.Goldberg.plug_identity
#print axioms VerificationMaster.Goldberg.plug_lip
#print axioms VerificationMaster.Goldberg.constrain_ok
#print axioms VerificationMaster.Goldberg.Diagrams.truth
#print axioms VerificationMaster.Goldberg.bind_apply
#print axioms VerificationMaster.Goldberg.Realizes.elementary
#print axioms VerificationMaster.Goldberg.occurs.compat
#print axioms VerificationMaster.Goldberg.Accurate.on
#print axioms VerificationMaster.Goldberg.Assembled.contains
#print axioms VerificationMaster.Goldberg.Diagrams.equal
#print axioms VerificationMaster.Goldberg.token_inj
#print axioms VerificationMaster.Goldberg.opcode_token
#print axioms VerificationMaster.Goldberg.Desk.mark
#print axioms VerificationMaster.Goldberg.Desk.pieces
#print axioms VerificationMaster.Goldberg.Desk.prev
#print axioms VerificationMaster.Goldberg.Recipe.more
#print axioms VerificationMaster.Goldberg.TableHome.write
#print axioms VerificationMaster.Goldberg.TableHome.beginScript
#print axioms VerificationMaster.Goldberg.TableHome.mergeScripts
#print axioms VerificationMaster.Goldberg.Carry.script
#print axioms VerificationMaster.Goldberg.desk_zf
#print axioms VerificationMaster.Goldberg.desk_hc
#print axioms VerificationMaster.Goldberg.Desk.express
#print axioms VerificationMaster.Goldberg.Desk.codes
#print axioms VerificationMaster.Goldberg.Desk.op
#print axioms VerificationMaster.Goldberg.script_read
#print axioms VerificationMaster.Goldberg.script_sound
#print axioms VerificationMaster.Goldberg.Desk.recipe
#print axioms VerificationMaster.Goldberg.Desk.proves
#print axioms VerificationMaster.Goldberg.Window.script
#print axioms VerificationMaster.Goldberg.opcode_zero
#print axioms VerificationMaster.Goldberg.script_truth
#print axioms VerificationMaster.Goldberg.serial_rename
#print axioms VerificationMaster.Goldberg.option_injection
#print axioms VerificationMaster.Goldberg.serial_injective
#print axioms VerificationMaster.Goldberg.serial_last
#print axioms VerificationMaster.Goldberg.edge_closed
#print axioms VerificationMaster.Goldberg.reflection
#print axioms VerificationMaster.Goldberg.strata_old
#print axioms VerificationMaster.Goldberg.rising_success
#print axioms VerificationMaster.Goldberg.rising_tree
#print axioms VerificationMaster.Goldberg.finite_segment
#print axioms VerificationMaster.Goldberg.finite_cuts
#print axioms VerificationMaster.Goldberg.first_bound
#print axioms VerificationMaster.Goldberg.flags_lim
#print axioms VerificationMaster.Goldberg.tape_real
#print axioms VerificationMaster.Goldberg.tape_lim
#print axioms VerificationMaster.Goldberg.signTest_code
#print axioms VerificationMaster.Goldberg.scoresTest_code
#print axioms VerificationMaster.Goldberg.Window.scoresTest_iff
#print axioms VerificationMaster.Goldberg.hasScores_code
#print axioms VerificationMaster.Goldberg.Window.hasScores_iff
#print axioms VerificationMaster.Goldberg.testPair_code
#print axioms VerificationMaster.Goldberg.pair_tree
#print axioms VerificationMaster.Goldberg.Origin.signed_scores
#print axioms VerificationMaster.Goldberg.replace_extra
#print axioms VerificationMaster.Goldberg.named_all
#print axioms VerificationMaster.Goldberg.named_imp
#print axioms VerificationMaster.Goldberg.Arena.next
#print axioms VerificationMaster.Goldberg.Arena.start
#print axioms VerificationMaster.Goldberg.observed
#print axioms VerificationMaster.Goldberg.tag_in
#print axioms VerificationMaster.Goldberg.scored
#print axioms VerificationMaster.Goldberg.slot_fn
#print axioms VerificationMaster.Goldberg.cell_code
#print axioms VerificationMaster.Goldberg.cell_iff
#print axioms VerificationMaster.Goldberg.real_doublets
#print axioms VerificationMaster.Goldberg.hc_closed
#print axioms VerificationMaster.Goldberg.hc_iff
#print axioms VerificationMaster.Goldberg.hc_pairSet
#print axioms VerificationMaster.Goldberg.hc_sing
#print axioms VerificationMaster.Goldberg.hc_pair
#print axioms VerificationMaster.Goldberg.hc_square
#print axioms VerificationMaster.Goldberg.hc_subset
#print axioms VerificationMaster.Goldberg.count_image
#print axioms VerificationMaster.Goldberg.count_onto
#print axioms VerificationMaster.Goldberg.hc_container
#print axioms VerificationMaster.Goldberg.wellpart_old
#print axioms VerificationMaster.Goldberg.objects_old
#print axioms VerificationMaster.Goldberg.object_iff
#print axioms VerificationMaster.Goldberg.objects_trans
#print axioms VerificationMaster.Goldberg.object_image
#print axioms VerificationMaster.Goldberg.Origin.unpack_names
#print axioms VerificationMaster.Goldberg.Origin.cited_reading
#print axioms VerificationMaster.Goldberg.trace_score
#print axioms VerificationMaster.Goldberg.predecessor
#print axioms VerificationMaster.Goldberg.real_object
#print axioms VerificationMaster.Goldberg.omega_object
#print axioms VerificationMaster.Goldberg.read_naturals
#print axioms VerificationMaster.Goldberg.NaturalAt.lookup
#print axioms VerificationMaster.Goldberg.hc_graph
#print axioms VerificationMaster.Goldberg.hc_tuple
#print axioms VerificationMaster.Goldberg.Supplies.extend
#print axioms VerificationMaster.Goldberg.Origin.supply
#print axioms VerificationMaster.Goldberg.issued_positive
#print axioms VerificationMaster.Goldberg.issued_sound
#print axioms VerificationMaster.Goldberg.stabilizes
#print axioms VerificationMaster.Goldberg.steady
#print axioms VerificationMaster.Goldberg.prior_equal
#print axioms VerificationMaster.Goldberg.no_lex_path
#print axioms VerificationMaster.Goldberg.names_in_level
#print axioms VerificationMaster.Goldberg.namesOne_code
#print axioms VerificationMaster.Goldberg.aleph_fn
#print axioms VerificationMaster.Goldberg.aleph_old
#print axioms VerificationMaster.Goldberg.next_aleph
#print axioms VerificationMaster.Goldberg.aleph_ord
#print axioms VerificationMaster.Goldberg.hart_step
#print axioms VerificationMaster.Goldberg.aleph_step
#print axioms VerificationMaster.Goldberg.aleph_increasing
#print axioms VerificationMaster.Goldberg.initial_hart
#print axioms VerificationMaster.Goldberg.aleph_initial
#print axioms VerificationMaster.Goldberg.aleph_ne
#print axioms VerificationMaster.Goldberg.real_below
#print axioms VerificationMaster.Goldberg.aleph_ranked
#print axioms VerificationMaster.Goldberg.aleph_cut
#print axioms VerificationMaster.Goldberg.base_ranked
#print axioms VerificationMaster.Goldberg.is_valid
#print axioms VerificationMaster.Goldberg.unpack_fn
#print axioms VerificationMaster.Goldberg.unpack_old
#print axioms VerificationMaster.Goldberg.unpack_surj
#print axioms VerificationMaster.Goldberg.unpack_cont
#print axioms VerificationMaster.Goldberg.StreamAt.up
#print axioms VerificationMaster.Goldberg.subcollapse
#print axioms VerificationMaster.Goldberg.success_tree
#print axioms VerificationMaster.Goldberg.success_tree_relative
#print axioms VerificationMaster.Goldberg.compare_types
#print axioms VerificationMaster.Goldberg.successor
#print axioms VerificationMaster.Goldberg.successor_relative
#print axioms VerificationMaster.Goldberg.first_initial
#print axioms VerificationMaster.Goldberg.first_total
#print axioms VerificationMaster.Goldberg.first_comparison
#print axioms VerificationMaster.Goldberg.first_support
#print axioms VerificationMaster.Goldberg.through_first
#print axioms VerificationMaster.Goldberg.common_bound_relative
#print axioms VerificationMaster.Goldberg.inputAt_code
#print axioms VerificationMaster.Goldberg.Origin.inputAt_iff
#print axioms VerificationMaster.Goldberg.input_code_below
#print axioms VerificationMaster.Goldberg.stream_unique
#print axioms VerificationMaster.Goldberg.dual_of_rep
#print axioms VerificationMaster.Goldberg.supported_at
#print axioms VerificationMaster.Goldberg.support_enlarge
#print axioms VerificationMaster.Goldberg.relay_pred
#print axioms VerificationMaster.Goldberg.Growing.synchronize
#print axioms VerificationMaster.Goldberg.home_zf
#print axioms VerificationMaster.Goldberg.home_hc
#print axioms VerificationMaster.Goldberg.TableHome.pairing
#print axioms VerificationMaster.Goldberg.TableHome.append
#print axioms VerificationMaster.Goldberg.TableHome.atomic
#print axioms VerificationMaster.Goldberg.TableHome.combine
#print axioms VerificationMaster.Goldberg.ticketEdges_mem
#print axioms VerificationMaster.Goldberg.ticketEdge_iff
#print axioms VerificationMaster.Goldberg.ticket.earlier
#print axioms VerificationMaster.Goldberg.ticket.later
#print axioms VerificationMaster.Goldberg.ticket.unique
#print axioms VerificationMaster.Goldberg.ticket.bounds
#print axioms VerificationMaster.Goldberg.ticket.below
#print axioms VerificationMaster.Goldberg.issue
#print axioms VerificationMaster.Goldberg.all_tickets
#print axioms VerificationMaster.Goldberg.seenTicket_code
#print axioms VerificationMaster.Goldberg.Window.ticket_iff
#print axioms VerificationMaster.Goldberg.Window.ticket_member
#print axioms VerificationMaster.Goldberg.timeline_code
#print axioms VerificationMaster.Goldberg.timeline_zf
#print axioms VerificationMaster.Goldberg.Window.timeline_value
#print axioms VerificationMaster.Goldberg.Window.timeline_bound
#print axioms VerificationMaster.Goldberg.localOp_code
#print axioms VerificationMaster.Goldberg.Window.op_iff
#print axioms VerificationMaster.Goldberg.nested_code
#print axioms VerificationMaster.Goldberg.prior_code
#print axioms VerificationMaster.Goldberg.Window.graphs
#print axioms VerificationMaster.Goldberg.num_missing
#print axioms VerificationMaster.Goldberg.naturalPair_code
#print axioms VerificationMaster.Goldberg.Window.pair_iff
#print axioms VerificationMaster.Goldberg.hasTraces_code
#print axioms VerificationMaster.Goldberg.hasTraces_iff
#print axioms VerificationMaster.Goldberg.hasData_code
#print axioms VerificationMaster.Goldberg.hasData_zf
#print axioms VerificationMaster.Goldberg.Window.data
#print axioms VerificationMaster.Goldberg.report
#print axioms VerificationMaster.Goldberg.Passage.truth
#print axioms VerificationMaster.Goldberg.Passage.transfer
#print axioms VerificationMaster.Goldberg.Passage.ordinal
#print axioms VerificationMaster.Goldberg.Passage.level
#print axioms VerificationMaster.Goldberg.Passage.embed_level
#print axioms VerificationMaster.Goldberg.trial_iff
#print axioms VerificationMaster.Goldberg.MovesOn.place
#print axioms VerificationMaster.Goldberg.strand_old
#print axioms VerificationMaster.Goldberg.follow
#print axioms VerificationMaster.Goldberg.truncate_cover
#print axioms VerificationMaster.Goldberg.trunc_less
#print axioms VerificationMaster.Goldberg.truncate_rank
#print axioms VerificationMaster.Goldberg.countable_union
#print axioms VerificationMaster.Goldberg.listsAs_code
#print axioms VerificationMaster.Goldberg.Window.lists_iff
#print axioms VerificationMaster.Goldberg.Window.listed
#print axioms VerificationMaster.Goldberg.allowed_code
#print axioms VerificationMaster.Goldberg.Window.allowed_iff
#print axioms VerificationMaster.Goldberg.plays
#print axioms VerificationMaster.Goldberg.unique_play
#print axioms VerificationMaster.Goldberg.match_digit
#print axioms VerificationMaster.Goldberg.Assembled.realizes
#print axioms VerificationMaster.Goldberg.Realizes.three
#print axioms VerificationMaster.Goldberg.Realizes.twin_iff
#print axioms VerificationMaster.Goldberg.Realizes.incoming
#print axioms VerificationMaster.Goldberg.initials_old
#print axioms VerificationMaster.Goldberg.LimitBase.higher
#print axioms VerificationMaster.Goldberg.LimitBase.many
#print axioms VerificationMaster.Goldberg.LimitBase.below
#print axioms VerificationMaster.Goldberg.witness
#print axioms VerificationMaster.Goldberg.flow_steady
#print axioms VerificationMaster.Goldberg.assignOne_exists
#print axioms VerificationMaster.Goldberg.guaranteed_iff
#print axioms VerificationMaster.Goldberg.guaranteed_total
#print axioms VerificationMaster.Goldberg.NamesOne.guaranteed
#print axioms VerificationMaster.Goldberg.full_old
#print axioms VerificationMaster.Goldberg.full_assign
#print axioms VerificationMaster.Goldberg.full_projection
#print axioms VerificationMaster.Goldberg.universal
#print axioms VerificationMaster.Goldberg.universal_relative
#print axioms VerificationMaster.Goldberg.enlarge_bound
#print axioms VerificationMaster.Goldberg.varying
#print axioms VerificationMaster.Goldberg.visible_at
#print axioms VerificationMaster.Goldberg.Report.see
#print axioms VerificationMaster.Goldberg.Report.state
#print axioms VerificationMaster.Goldberg.bottom_good
#print axioms VerificationMaster.Goldberg.collapse_of_bottom
#print axioms VerificationMaster.Goldberg.bottom_of_rank
#print axioms VerificationMaster.Goldberg.collapse_unique
#print axioms VerificationMaster.Goldberg.key_old
#print axioms VerificationMaster.Goldberg.key_typed
#print axioms VerificationMaster.Goldberg.hit_key
#print axioms VerificationMaster.Goldberg.blocks_length
#print axioms VerificationMaster.Goldberg.prepared_code
#print axioms VerificationMaster.Goldberg.prepared_zf
#print axioms VerificationMaster.Goldberg.window_self
#print axioms VerificationMaster.Goldberg.Window.home
#print axioms VerificationMaster.Goldberg.Window.up
#print axioms VerificationMaster.Goldberg.Window.descend
#print axioms VerificationMaster.Goldberg.Window.down0
#print axioms VerificationMaster.Goldberg.Window.down1
#print axioms VerificationMaster.Goldberg.Window.down2
#print axioms VerificationMaster.Goldberg.Window.down3
#print axioms VerificationMaster.Goldberg.Window.down4
#print axioms VerificationMaster.Goldberg.Window.down5
#print axioms VerificationMaster.Goldberg.Window.index_iff
#print axioms VerificationMaster.Goldberg.Window.test_iff
#print axioms VerificationMaster.Goldberg.Window.word_iff
#print axioms VerificationMaster.Goldberg.Window.document_iff
#print axioms VerificationMaster.Goldberg.Window.names
#print axioms VerificationMaster.Goldberg.windowCode.binary
#print axioms VerificationMaster.Goldberg.within_iff
#print axioms VerificationMaster.Goldberg.window_tree
#print axioms VerificationMaster.Goldberg.Window.test
#print axioms VerificationMaster.Goldberg.Window.domain
#print axioms VerificationMaster.Goldberg.Window.accepts_zf
#print axioms VerificationMaster.Goldberg.Window.interpret
#print axioms VerificationMaster.Goldberg.Window.legal_iff
#print axioms VerificationMaster.Goldberg.Window.hit_iff
#print axioms VerificationMaster.Goldberg.PathTo.reaches
#print axioms VerificationMaster.Goldberg.RootedIn.bare
#print axioms VerificationMaster.Goldberg.depth_path
#print axioms VerificationMaster.Goldberg.Bare.rooted_in
#print axioms VerificationMaster.Goldberg.rooted_code
#print axioms VerificationMaster.Goldberg.internal_limit
#print axioms VerificationMaster.Goldberg.realizes
#print axioms VerificationMaster.Goldberg.Desk.legal7
#print axioms VerificationMaster.Goldberg.Desk.tests7
#print axioms VerificationMaster.Goldberg.Desk.word_rel
#print axioms VerificationMaster.Goldberg.Desk.document_rel
#print axioms VerificationMaster.Goldberg.Desk.document_iff
#print axioms VerificationMaster.Goldberg.Desk.index_iff
#print axioms VerificationMaster.Goldberg.Desk.test_iff
#print axioms VerificationMaster.Goldberg.Desk.word_iff
#print axioms VerificationMaster.Goldberg.signal_eq
#print axioms VerificationMaster.Goldberg.signal_agree
#print axioms VerificationMaster.Goldberg.signal_small
#print axioms VerificationMaster.Goldberg.recording
