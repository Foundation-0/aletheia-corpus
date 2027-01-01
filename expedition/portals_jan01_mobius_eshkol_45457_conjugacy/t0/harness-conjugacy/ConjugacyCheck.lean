import HarnessLisp

namespace HarnessLisp.ConjugacyCheck
open Unmarked Recovery RichTree RichTree.X UniversalHarness UniversalIso DataInternal

variable {H K : System}

-- The hypothesis below spells out the quantifiers with no convenience
-- predicate, shared program, translation or observation comparison.
example (a : DataModel.Format H)
    (evaluation : ∃ b : Flow.C, ∀ s p x y t, a.run s p x y t ↔ Flow.Executes b p s x y t)
    (coverage : ∀ (b : Flow.C) (z : X), ∃ p, ∀ s x y t,
      a.run s p x y t ↔ Flow.Executes b z s x y t)
    (bind : ∃ q, ∀ p z, ∃ b u, a.run nil q (cell p z) b u ∧
      ∀ s x y t, a.run s b x y t ↔ a.run s p (cell z x) y t) :
    Nonempty (Iso H T) := necessity ⟨a,evaluation,coverage,bind⟩

example (a : DataModel.Format H) (evaluation : Computed a.run) (make : X → X)
    (computes : DataFlow.Total make)
    (realizes : ∀ b : Flow.C, ∃ k : X, ∀ z s x y t,
      a.run s (make (cell k z)) x y t ↔ Flow.Executes b z s x y t) :
    Nonempty (Iso H T) := programmable_iff.mp ⟨a,evaluation,make,computes,realizes⟩

example : Complete T := reference
example : Complete H ↔ Nonempty (Iso H T) := characterization
example : Programmable H ↔ Nonempty (Iso H T) := programmable_iff
example (a : Complete H) (b : Complete K) : Nonempty (Iso H K) := categorical a b
example (h : Complete H) : H.Capable ∧ Nonempty H.Strong ∧ H.Evolves :=
  UniversalFeatures.capable h

example (a : DataModel.Format H) (h : Computed a.run) (c : Covers a.run) (b : Binds a.run) :
    ∃ f : Iso H T, DataFlow.Total (fun z => f.toHom.code (a.obj z)) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code z)) ∧ (∀ s, f.toHom.state s = a.put s) :=
  effective_iso a h c b

example (a : Complete H) : ∃ u : Aut H, (∀ s, u.toHom.state s = s) ∧
    ∀ x, u.toHom.code x ≠ x := UniversalSymmetry.free a

example : Complete (UniversalRedundancy.machine DataFlow.l) :=
  UniversalRedundancy.discard.1

-- In the code layout example of Section 9, every isomorphism moves save.
example (i : Iso (UniversalRedundancy.machine DataFlow.l) T) : i.toHom.code save ≠ save :=
  UniversalRedundancy.moves_save i

-- Instantiate Section 9 with a concrete bijection and two distinct snapshots.
example :
    let e := Flattening.standard
    let a := e.encode (nil, nil)
    let b := e.encode (nil, cell nil nil)
    let M := Flattening.machine e e a b
    let h := Flattening.swap a b
    (∀ p z w, Flattening.flat e e T.run p z w ↔ Flattening.flat e e M.run (h p) (h z) (h w)) ∧
    (∃ f : Iso T M, ∀ s, f.toHom.state s = s) ∧
    (∀ f : Iso T M, f.toHom.code ≠ h) := by
  obtain ⟨_, _, _, _, graph, iso, fails⟩ :=
    Flattening.counterexample Flattening.standard Flattening.standard nil (cell nil nil) (by decide)
  exact ⟨graph, iso, fails⟩

-- The same reference machine on both sides. The identity lifts, yet
-- some other valid simultaneous renaming cannot be used by any homomorphism.
example :
    let U := Unary.flatten T.run
    Unary.Godel U ∧
      (∃ h : Unary.Renaming U U, Unary.Transports T.run T.run h.code id) ∧
      (∃ h : Unary.Renaming U U, ¬ ∃ g : X → X,
        g nil = nil ∧ Unary.Transports T.run T.run h.code g) := by
  obtain ⟨_, u, _, bad⟩ := Unary.canonical_failure acceptable_T acceptable_T
  exact ⟨u, ⟨⟨id, id, .copy, .copy, fun _ => rfl, fun _ => rfl, fun _ _ _ => Iff.rfl⟩,
             fun _ _ _ _ _ hit => hit⟩, bad⟩

-- Each machine is represented before choosing a second machine or
-- assuming the unary theorem. The five coordinates are unchanged.
example {R : DataFlow.Run} (r : DataCriterion.Acceptable R) :
    (∃ U, Unary.Godel U ∧ Unary.Protocol.run U = R) ∧
    (∃ V, Unary.Godel V ∧ Unary.Stream.run V = R) :=
  ⟨Unary.Protocol.presentation r, Unary.Stream.presentation r⟩

-- The parameterized proof takes the unary statement as a black box.
-- The next instance supplies its independent tree-calculus proof.
example (vs : Unary.Numerical.Theorem30) : Complete H ↔ Nonempty (Iso H T) :=
  Unary.Reduction.from_naturals vs

example : Complete H ↔ Nonempty (Iso H T) :=
  Unary.Reduction.from_naturals (Unary.Numerical.theorem30_iff.mpr Unary.theorem30)

example (a : DataModel.Format H) (b : DataModel.Format K)
    (r : Computed a.run ∧ Covers a.run ∧ Binds a.run)
    (q : Computed b.run ∧ Covers b.run ∧ Binds b.run) :
    ∃ f : Iso H K,
      DataFlow.Total (fun z => b.val (f.toHom.code (a.obj z))) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code (b.obj z))) ∧
      (∀ s, b.put (f.toHom.state s) = a.put s) :=
  Unary.Reduction.effective Unary.theorem30 a b r q

-- The multi-call interpretation lifts every witness with its actual value map.
example {U V : Unary.Graph} (u : Unary.Godel U) (v : Unary.Godel V)
    (h : Unary.Renaming U V) :
    Complete (Unary.Protocol.system u) ∧ Complete (Unary.Protocol.system v) ∧
      ∃ f : Iso (Unary.Protocol.system u) (Unary.Protocol.system v), f.toHom.code = h.code :=
  ⟨Unary.Protocol.complete u, Unary.Protocol.complete v, Unary.Protocol.lift u v h, rfl⟩

example (s : X) (e : List RichLambda.Closure) (t : RichLambda.Term) (y u : X) :
    T.run s (RichLambda.compile t) (RichLambda.env e) y u ↔
      ∃ v, RichLambda.Eval e t v ∧ y = RichLambda.encode v ∧ u = s :=
  RichLambda.exact_run

example : Product.D.Capable ∧ Product.D.Separated ∧ ¬ Nonempty (Iso Product.D T) :=
  ⟨Product.capable, Product.separated, Product.different⟩

example (h : Complete H) (P : H.S → Prop)
    (step : ∀ {s p x y t}, H.run s p x y t → P s → P t) (s t : H.S) :
    P s ↔ P t := State.invariant h P step s t

-- Internal generation and live values, independent of categoricity.
example : ∃ a : T.X, Width.Generates T (fun _ : Fin 1 => a) ∧
    ∀ (N : System) (f g : Hom T N), f.code a = g.code a → f = g :=
  Width.generator

example : Width.Candidate T ∧ Width.Minimum T 3 ∧
    ∀ M : System, Width.Universal M → ∀ k, Width.Feasible M k → 3 ≤ k :=
  Width.least

example : Width.Visits T 3 ∧ ∀ k, Width.Visits T k → 3 ≤ k := Width.relaxed

example : Width.Candidate Product.D ∧ Width.Minimum Product.D 3 ∧
    ¬ Nonempty (Iso Product.D T) := Width.tie

example (h : Complete H) : Width.Minimum H 3 := Width.complete_minimum h

-- A lossless round trip is enough to derive the old conditions.
example (a : DataModel.Format H) (e : Computed a.run) (post : Relay.Post a.run)
    (d : H.X → X) (h : Relay.Reads H d) (round : Relay.Routes H d 1) :
    Complete H := Relay.complete ⟨a, e, post⟩ ⟨d, h, round⟩

example : Relay.Optimal H ↔ Complete H := Relay.complete_iff
example : Relay.Optimal H ↔ Nonempty (Iso H T) := Relay.characterization
example : Relay.JointMinimum H ↔ Nonempty (Iso H T) := Relay.joint_iff
example (h : Relay.Optimal H) (g : Relay.Optimal K) : Nonempty (Iso H K) :=
  Relay.unique h g

example : Relay.Budget T 1 3 1 ∧
    ∀ (N : System) i j l, Relay.Budget N i j l → 1 ≤ i ∧ 3 ≤ j ∧ 1 ≤ l :=
  Relay.joint

example : ∃ M : System, Relay.Software M ∧ Relay.Minimum M 2 := Relay.intermediate
example : Relay.Software Product.D ∧ Width.Minimum Product.D 3 ∧
    ∀ k, ¬ Relay.Feasible Product.D k :=
  ⟨Relay.separate.1, Relay.separate.2.2.1, Relay.separate.2.2.2.2⟩

end HarnessLisp.ConjugacyCheck

#print axioms HarnessLisp.DataCompile.total
#print axioms HarnessLisp.DataCompile.compile
#print axioms HarnessLisp.DataCriterion.erase
#print axioms HarnessLisp.DataField.specialize
#print axioms HarnessLisp.DataFresh.unique_output
#print axioms HarnessLisp.DataFresh.deterministic
#print axioms HarnessLisp.DataFresh.build
#print axioms HarnessLisp.DataFresh.header
#print axioms HarnessLisp.DataFresh.many
#print axioms HarnessLisp.DataFresh.fresh
#print axioms HarnessLisp.DataInternal.effective
#print axioms HarnessLisp.DataInternal.computed_of_effective
#print axioms HarnessLisp.DataInternal.extraction
#print axioms HarnessLisp.DataInternal.acceptable
#print axioms HarnessLisp.DataInternal.full
#print axioms HarnessLisp.DataInternal.binds
#print axioms HarnessLisp.DataIso.direct
#print axioms HarnessLisp.DataIso.fixed
#print axioms HarnessLisp.DataIso.unique
#print axioms HarnessLisp.DataMain.effective
#print axioms HarnessLisp.DataMain.universal
#print axioms HarnessLisp.DataMain.complete
#print axioms HarnessLisp.DataMain.reference
#print axioms HarnessLisp.DataMain.effective_iso
#print axioms HarnessLisp.DataMain.necessity
#print axioms HarnessLisp.DataMain.characterization
#print axioms HarnessLisp.DataModel.Format.recover
#print axioms HarnessLisp.DataModel.categorical
#print axioms HarnessLisp.DataModel.pull_run
#print axioms HarnessLisp.DataModel.invariant
#print axioms HarnessLisp.DataModel.iff_iso
#print axioms HarnessLisp.DataPad.boundary_iff
#print axioms HarnessLisp.DataPad.inverse
#print axioms HarnessLisp.DataPad.pad
#print axioms HarnessLisp.DataPad.equivalence
#print axioms HarnessLisp.DataRoute.undo
#print axioms HarnessLisp.DataRoute.larger
#print axioms HarnessLisp.DataRoute.decreases
#print axioms HarnessLisp.DataRoute.chain
#print axioms HarnessLisp.DataRoute.incoming
#print axioms HarnessLisp.DataRoute.outgoing
#print axioms HarnessLisp.DataRoute.left
#print axioms HarnessLisp.DataRoute.right
#print axioms HarnessLisp.DataRoute.edge
#print axioms HarnessLisp.DataRoute.trace_mark
#print axioms HarnessLisp.DataRoute.total_F
#print axioms HarnessLisp.DataRoute.total_G
#print axioms HarnessLisp.DataRoute.total_prev
#print axioms HarnessLisp.DataRoute.total_tick
#print axioms HarnessLisp.DataRoute.total_mark
#print axioms HarnessLisp.DataRoute.uniform_go
#print axioms HarnessLisp.DataRoute.uniform_back
#print axioms HarnessLisp.DataWrap.prep_ok
#print axioms HarnessLisp.DataWrap.result_ok
#print axioms HarnessLisp.DataWrap.program
#print axioms HarnessLisp.DataWrap.action
#print axioms HarnessLisp.DataWrap.header
#print axioms HarnessLisp.Flattening.simultaneous
#print axioms HarnessLisp.Flattening.acceptable
#print axioms HarnessLisp.Flattening.complete
#print axioms HarnessLisp.Flattening.constant_output
#print axioms HarnessLisp.Flattening.obstruction
#print axioms HarnessLisp.Flattening.counterexample
#print axioms HarnessLisp.FlowCompile.sound
#print axioms HarnessLisp.FlowCompile.reflectFuel
#print axioms HarnessLisp.FlowCompile.exact_body
#print axioms HarnessLisp.FlowCompile.exact_run
#print axioms HarnessLisp.FlowCompile.realizes
#print axioms HarnessLisp.FlowEqual.det
#print axioms HarnessLisp.FlowEqual.equal
#print axioms HarnessLisp.FlowEval.exact_run
#print axioms HarnessLisp.FlowEval.exact_step
#print axioms HarnessLisp.Product.capable
#print axioms HarnessLisp.Product.isolated
#print axioms HarnessLisp.Product.separated
#print axioms HarnessLisp.Product.rectangle
#print axioms HarnessLisp.Product.no_cover
#print axioms HarnessLisp.Product.incomplete
#print axioms HarnessLisp.Product.different
#print axioms HarnessLisp.RichLambda.lookup_iff
#print axioms HarnessLisp.RichLambda.invoke_iff
#print axioms HarnessLisp.RichLambda.sound
#print axioms HarnessLisp.RichLambda.reflectFuel
#print axioms HarnessLisp.RichLambda.exact_run
#print axioms HarnessLisp.RichLambda.terminates_iff
#print axioms HarnessLisp.RichLive.atIndex_ok
#print axioms HarnessLisp.RichLive.reader_ok
#print axioms HarnessLisp.RichLive.push_ok
#print axioms HarnessLisp.RichLive.serial
#print axioms HarnessLisp.RichLive.build_ok
#print axioms HarnessLisp.RichLive.apply_iff
#print axioms HarnessLisp.RichLive.diag_iff
#print axioms HarnessLisp.RichLive.capable
#print axioms HarnessLisp.RichLive.diverges
#print axioms HarnessLisp.RichTree.runOp_sound
#print axioms HarnessLisp.RichTree.runOp_complete
#print axioms HarnessLisp.RichTree.runFuel_sound
#print axioms HarnessLisp.RichTree.runFuel_complete
#print axioms HarnessLisp.RichTree.run_iff_fuel
#print axioms HarnessLisp.RichTree.deterministic
#print axioms HarnessLisp.State.overwrite
#print axioms HarnessLisp.State.reachable
#print axioms HarnessLisp.State.invariant
#print axioms HarnessLisp.TreeBasic.of_circuit
#print axioms HarnessLisp.TreeBound.bigger_total
#print axioms HarnessLisp.TreeBound.unbounded
#print axioms HarnessLisp.TreeFold.fold
#print axioms HarnessLisp.TreeOrder.next_nil
#print axioms HarnessLisp.TreeOrder.next_end
#print axioms HarnessLisp.TreeOrder.next_move
#print axioms HarnessLisp.TreeOrder.prev_nil
#print axioms HarnessLisp.TreeOrder.prev_start
#print axioms HarnessLisp.TreeOrder.prev_begin
#print axioms HarnessLisp.TreeOrder.prev_move
#print axioms HarnessLisp.TreeOrder.next_cell
#print axioms HarnessLisp.TreeOrder.prev_next
#print axioms HarnessLisp.TreeOrder.next_prev
#print axioms HarnessLisp.TreeOrder.enum_zero
#print axioms HarnessLisp.TreeOrder.enum_succ
#print axioms HarnessLisp.TreeOrder.covers
#print axioms HarnessLisp.TreeOrder.injective
#print axioms HarnessLisp.TreeOrder.step
#print axioms HarnessLisp.TreeOrder.previous
#print axioms HarnessLisp.TreeSeek.ticking
#print axioms HarnessLisp.TreeSeek.trace
#print axioms HarnessLisp.TreeSeek.seek
#print axioms HarnessLisp.UniversalFeatures.serial
#print axioms HarnessLisp.UniversalFeatures.capable
#print axioms HarnessLisp.UniversalIso.computed
#print axioms HarnessLisp.UniversalIso.acceptable_T
#print axioms HarnessLisp.UniversalIso.normal
#print axioms HarnessLisp.UniversalIso.full_of_covers
#print axioms HarnessLisp.UniversalIso.covers
#print axioms HarnessLisp.UniversalIso.conditions
#print axioms HarnessLisp.UniversalIso.uniform
#print axioms HarnessLisp.UniversalIso.reference
#print axioms HarnessLisp.UniversalIso.strengthen
#print axioms HarnessLisp.UniversalIso.invariant
#print axioms HarnessLisp.UniversalIso.categorical
#print axioms HarnessLisp.UniversalIso.necessity
#print axioms HarnessLisp.UniversalIso.characterization
#print axioms HarnessLisp.UniversalIso.no_roles
#print axioms HarnessLisp.UniversalIso.programmable_iff
#print axioms HarnessLisp.UniversalIso.effective_iso
#print axioms HarnessLisp.UniversalRedundancy.acceptable
#print axioms HarnessLisp.UniversalRedundancy.absorbed
#print axioms HarnessLisp.UniversalRedundancy.discard
#print axioms HarnessLisp.UniversalRedundancy.moves_save
#print axioms HarnessLisp.UniversalSymmetry.moved
#print axioms HarnessLisp.UniversalSymmetry.free
#print axioms HarnessLisp.UniversalSymmetry.no_fixed_value
#print axioms HarnessLisp.UniversalSymmetry.nonunique
#print axioms HarnessLisp.Unmarked.System.Evolution.first
#print axioms HarnessLisp.Unmarked.System.Evolution.advance
#print axioms HarnessLisp.Unmarked.System.Evolution.next
#print axioms HarnessLisp.Unmarked.System.Evolution.separate
#print axioms HarnessLisp.Unmarked.System.evolves_of_strong
#print axioms HarnessLisp.Conjugacy.matching
#print axioms HarnessLisp.Conjugacy.effective
#print axioms HarnessLisp.Flattening.twice
#print axioms HarnessLisp.DataFlow.Program.iterate
#print axioms HarnessLisp.Unary.Numerical.godel_iff
#print axioms HarnessLisp.Unary.Numerical.partial_iff
#print axioms HarnessLisp.Unary.Numerical.theorem30_iff
#print axioms HarnessLisp.Unary.Protocol.Param.comp
#print axioms HarnessLisp.Unary.Protocol.Param.pair
#print axioms HarnessLisp.Unary.Protocol.Param.total
#print axioms HarnessLisp.Unary.Protocol.acceptable
#print axioms HarnessLisp.Unary.Protocol.apply_program
#print axioms HarnessLisp.Unary.Protocol.builder
#print axioms HarnessLisp.Unary.Protocol.complete
#print axioms HarnessLisp.Unary.Protocol.effective
#print axioms HarnessLisp.Unary.Protocol.emits
#print axioms HarnessLisp.Unary.Protocol.family_effective
#print axioms HarnessLisp.Unary.Protocol.lift_calls
#print axioms HarnessLisp.Unary.Protocol.present_system
#print axioms HarnessLisp.Unary.Protocol.presentation
#print axioms HarnessLisp.Unary.Protocol.presentations
#print axioms HarnessLisp.Unary.Protocol.reduction
#print axioms HarnessLisp.Unary.Protocol.restore
#print axioms HarnessLisp.Unary.Protocol.send_split
#print axioms HarnessLisp.Unary.Protocol.split_program
#print axioms HarnessLisp.Unary.Protocol.split_unique
#print axioms HarnessLisp.Unary.Protocol.state_inverse
#print axioms HarnessLisp.Unary.Protocol.state_next
#print axioms HarnessLisp.Unary.Protocol.state_nil
#print axioms HarnessLisp.Unary.Protocol.state_total
#print axioms HarnessLisp.Unary.Protocol.transport
#print axioms HarnessLisp.Unary.Protocol.unique
#print axioms HarnessLisp.Unary.Protocol.universal
#print axioms HarnessLisp.Unary.Protocol.via_presentations
#print axioms HarnessLisp.Unary.Reduction.categorical
#print axioms HarnessLisp.Unary.Reduction.characterization
#print axioms HarnessLisp.Unary.Reduction.effective
#print axioms HarnessLisp.Unary.Reduction.from_naturals
#print axioms HarnessLisp.Unary.Reserve.Bank.builder
#print axioms HarnessLisp.Unary.Reserve.Bank.compile
#print axioms HarnessLisp.Unary.Reserve.Bank.inject
#print axioms HarnessLisp.Unary.Reserve.Bank.make
#print axioms HarnessLisp.Unary.Reserve.Bank.selector
#print axioms HarnessLisp.Unary.Reserve.represent
#print axioms HarnessLisp.Unary.Stream.emits
#print axioms HarnessLisp.Unary.Stream.family_effective
#print axioms HarnessLisp.Unary.Stream.lift_calls
#print axioms HarnessLisp.Unary.Stream.presentation
#print axioms HarnessLisp.Unary.Stream.reduction
#print axioms HarnessLisp.Unary.Theorem30.witness
#print axioms HarnessLisp.Unary.canonical_failure
#print axioms HarnessLisp.Unary.centralizer
#print axioms HarnessLisp.Unary.fixes_dead
#print axioms HarnessLisp.Unary.flatten_godel
#print axioms HarnessLisp.Unary.hosts_salted
#print axioms HarnessLisp.Unary.inhabited
#print axioms HarnessLisp.Unary.intertwines
#print axioms HarnessLisp.Unary.matching
#print axioms HarnessLisp.Unary.move_other
#print axioms HarnessLisp.Unary.no_direct_lift
#print axioms HarnessLisp.Unary.no_direct_reduction
#print axioms HarnessLisp.Unary.padding
#print axioms HarnessLisp.Unary.pair_failure
#print axioms HarnessLisp.Unary.reach
#print axioms HarnessLisp.Unary.reads_state
#print axioms HarnessLisp.Unary.salt_size
#print axioms HarnessLisp.Unary.simultaneous
#print axioms HarnessLisp.Unary.state_injective
#print axioms HarnessLisp.Unary.system_failure
#print axioms HarnessLisp.Unary.test_result
#print axioms HarnessLisp.Unary.theorem30
#print axioms HarnessLisp.Unary.twisted

#print axioms HarnessLisp.Flow.certificate
#print axioms HarnessLisp.Width.Generates.hom_ext
#print axioms HarnessLisp.Width.Generates.map
#print axioms HarnessLisp.Width.Generates.positive
#print axioms HarnessLisp.Width.Infinite.counterexample
#print axioms HarnessLisp.Width.Loads.successor
#print axioms HarnessLisp.Width.Schedule.exact_call
#print axioms HarnessLisp.Width.Schedule.generates
#print axioms HarnessLisp.Width.bound
#print axioms HarnessLisp.Width.candidate_iff
#print axioms HarnessLisp.Width.complete
#print axioms HarnessLisp.Width.complete_minimum
#print axioms HarnessLisp.Width.driver
#print axioms HarnessLisp.Width.equal_cost
#print axioms HarnessLisp.Width.generator
#print axioms HarnessLisp.Width.invariant
#print axioms HarnessLisp.Width.least
#print axioms HarnessLisp.Width.lower
#print axioms HarnessLisp.Width.minimum_iff
#print axioms HarnessLisp.Width.obstruction
#print axioms HarnessLisp.Width.product
#print axioms HarnessLisp.Width.product_upper
#print axioms HarnessLisp.Width.rank_one
#print axioms HarnessLisp.Width.reference
#print axioms HarnessLisp.Width.relaxed
#print axioms HarnessLisp.Width.requests
#print axioms HarnessLisp.Width.resumable
#print axioms HarnessLisp.Width.safe
#print axioms HarnessLisp.Width.three
#print axioms HarnessLisp.Width.tie
#print axioms HarnessLisp.Width.unique
#print axioms HarnessLisp.Width.upper
#print axioms HarnessLisp.Width.visits
#print axioms HarnessLisp.Width.visits_lower

#print axioms HarnessLisp.PointTest.invariant
#print axioms HarnessLisp.PointTest.no_corner
#print axioms HarnessLisp.PointTest.no_rectangle
#print axioms HarnessLisp.PointTest.no_sync
#print axioms HarnessLisp.PointTest.product
#print axioms HarnessLisp.PointTest.reference
#print axioms HarnessLisp.PointTest.separated
#print axioms HarnessLisp.Product.computed
#print axioms HarnessLisp.Relay.acceptable
#print axioms HarnessLisp.Relay.bound
#print axioms HarnessLisp.Relay.bounds
#print axioms HarnessLisp.Relay.budget_iff
#print axioms HarnessLisp.Relay.characterization
#print axioms HarnessLisp.Relay.complete
#print axioms HarnessLisp.Relay.complete_iff
#print axioms HarnessLisp.Relay.data
#print axioms HarnessLisp.Relay.intermediate
#print axioms HarnessLisp.Relay.internal
#print axioms HarnessLisp.Relay.invariant
#print axioms HarnessLisp.Relay.inverse_pairs
#print axioms HarnessLisp.Relay.joint
#print axioms HarnessLisp.Relay.joint_iff
#print axioms HarnessLisp.Relay.least
#print axioms HarnessLisp.Relay.lift_full
#print axioms HarnessLisp.Relay.minimum_iff
#print axioms HarnessLisp.Relay.no_pair
#print axioms HarnessLisp.Relay.no_product
#print axioms HarnessLisp.Relay.no_sync
#print axioms HarnessLisp.Relay.of_acceptable
#print axioms HarnessLisp.Relay.of_candidate
#print axioms HarnessLisp.Relay.one_coordinate
#print axioms HarnessLisp.Relay.optimum
#print axioms HarnessLisp.Relay.positive
#print axioms HarnessLisp.Relay.read_total
#print axioms HarnessLisp.Relay.reference
#print axioms HarnessLisp.Relay.separate
#print axioms HarnessLisp.Relay.software_iff
#print axioms HarnessLisp.Relay.software_of_strong
#print axioms HarnessLisp.Relay.two
#print axioms HarnessLisp.Relay.unique
#print axioms HarnessLisp.Relay.universal
#print axioms HarnessLisp.SerialCode.acceptable
#print axioms HarnessLisp.SerialCode.of_strong
#print axioms HarnessLisp.SerialCode.post
