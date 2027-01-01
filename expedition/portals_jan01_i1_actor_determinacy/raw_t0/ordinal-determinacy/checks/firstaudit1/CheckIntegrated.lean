import Certificate
import Lean.Elab.Command

open UniversalDet SieveTransport ZFSet

example : Sieve.Standard ambient := VerificationMaster.standard
example : Sieve.ZFC ambient := VerificationMaster.zfc
example : Sieve.initial ambient ↔ ∃ Ω, Standard.StructureVopenka Ω := VerificationMaster.initial
example : Sieve.Joint ambient := VerificationMaster.joint
example : Sieve.SameWitness ambient := VerificationMaster.same
example : Sieve.B ambient := VerificationMaster.companion
example : Sieve.G ambient := VerificationMaster.exterior
example : ∀ W : Z, Sieve.F (Sieve.inside W) := VerificationMaster.Selection.external
example {W : Z} (m : ModelsZF W) :
    Sieve.extenders (Sieve.inside W) ↔ UnboundedExtendibles W := extenders_iff m
example {W : Z} (m : ModelsZFC W) (u : Foundations.UnboundedSupercompacts W) :
    Sieve.N (Sieve.inside W) = Sieve.inside (Foundations.Berkeley.N W).carrier :=
  VerificationMaster.identity m u
example {W X A : Z} (m : ModelsZF W) (h : X ∈ W) :
    (∀ k, Sieve.ordinal (Sieve.inside W) k → Sieve.complementing (Sieve.inside W) X A k) ↔
    ExteriorHigh.Absolute W X A := VerificationMaster.Nice.absolute m h

#print axioms SieveDelivery.statements
#print axioms SieveDelivery.realization
#print axioms VerificationMaster.Selection.external
#print axioms VerificationMaster.same
example : Sieve.A (fun _ : Z => True) := SieveTransport.main
example : ∀ W : Z, Sieve.C (Sieve.inside W) := gameUA
example : ∀ W : Z, Sieve.E (Sieve.inside W) := classTower
example : ∀ W : Z, Sieve.Words (Sieve.inside W) := SieveTransport.words
example : ∀ W : Z, Sieve.Bare (Sieve.inside W) := bare
example : ∀ W : Z, Sieve.ZF (Sieve.inside W) → Sieve.criterion (Sieve.inside W) := criterion
example (h : Sieve.initial ambient) :
    ∃ W, Sieve.ctm ambient W ∧
      let w := Sieve.inside W
      let d := Sieve.inside (Foundations.Berkeley.N W).carrier
      Sieve.Together w d ∧ Sieve.companion w d ∧ Sieve.patterns w d ∧
        Sieve.Words d ∧ Sieve.Bare d := onCarrier h
example {W d x : Z} (m : ModelsZF W) (hd : d ∈ W) :
    Sieve.constructible (Sieve.inside W) (Foundations.Berkeley.sets W d)
        (Sieve.inside (Foundations.Berkeley.filter W d)) x ↔
      ∃ α : Ord, α.toZFSet ∈ W ∧ x ∈ Foundations.Berkeley.level W d α :=
  constructible_iff m hd
example {W X A : Z} (m : ModelsZF W) (hx : X ∈ W) (h : ExteriorHigh.ArbitrarilyHigh W X A) :
    Sieve.properClass (Sieve.inside W) (fun k => Sieve.cardinal (Sieve.inside W) k ∧
      Sieve.homogeneous (Sieve.inside W) X A k) := high m hx h

example : ∀ W : Z, Sieve.D (Sieve.inside W) := SieveTransport.martincrit
example : ∀ x y : Z, Sieve.reducible (SieveTransport.Real.stream x)
    (SieveTransport.Real.stream y) ↔ Boundary.Computes y x := SieveTransport.RM.correct
#print axioms SieveTransport.martincrit
#print axioms SieveTransport.RM.correct
#print axioms SieveTransport.same
#print axioms SieveTransport.constructible_iff
#print axioms SieveTransport.gameUA
#print axioms SieveTransport.classTower
#print axioms SieveTransport.words
#print axioms SieveTransport.bare
#print axioms SieveTransport.criterion
#print axioms SieveTransport.exterior
#print axioms SieveTransport.high

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut locals := #[]
  let mut modules : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if n.toString.startsWith "Transport" || n.toString.startsWith "Sieve" ||
        n == `Certificate || n.toString.startsWith "VerificationMaster." ||
        n.toString.startsWith "Standard." || n.toString.startsWith "ExteriorHigh." then
      modules := modules + 1
      locals := locals ++ data.constNames
      logInfo m!"MODULE {n} {data.constNames.size}"
  let groups : Array (Name × Array Name) := #[
    (``SieveTransport.martincrit, #[``SieveTransport.RM.correct,``SieveTransport.Real.transfer,
      ``SieveTransport.RM.from_run,``SieveTransport.RM.to_run,``SieveTransport.equivalences,
      ``Stronger.martin_part,``SieveTransport.ad_iff,``SieveTransport.Real.cones]),
    (``SieveTransport.RM.correct, #[``SieveTransport.RM.execute,``SieveTransport.RM.implements,
      ``SieveTransport.RM.compile,``SieveTransport.RM.minimize,``SieveTransport.RM.Calc.iterate]),
    (``SieveDelivery.statements, #[``VerificationMaster.initial,``VerificationMaster.joint,
      ``VerificationMaster.same,``SieveTransport.main,``VerificationMaster.companion,
      ``VerificationMaster.exterior,``VerificationMaster.Selection.external,``SieveTransport.gameUA,
      ``SieveTransport.martincrit,``SieveTransport.classTower,``SieveTransport.words,
      ``SieveTransport.bare,``SieveTransport.criterion]),
    (``SieveDelivery.realization, #[``SieveTransport.same,``VerificationMaster.restoration,
      ``SieveTransport.martincrit,``VerificationMaster.Selection.external,``Expanded.paper]),
    (``VerificationMaster.Selection.external, #[``VerificationMaster.first_two,
      ``VerificationMaster.Nice.absolute,``VerificationMaster.GH.many,``ExteriorHigh.high,
      ``SieveTransport.exterior,``SieveTransport.high]),
    (``VerificationMaster.same, #[``SieveTransport.same,``VerificationMaster.restoration]),
    (``VerificationMaster.identity, #[``VerificationMaster.GH.seeds,
      ``VerificationMaster.GH.filter,``SieveTransport.constructible_iff]),
    (``SieveTransport.extenders_iff, #[``SieveTransport.extendible_iff,``SieveTransport.rank_unique]),
    (``SieveTransport.defines_iff, #[``SieveTransport.in1,``SieveTransport.out1]),
    (``SieveTransport.regular_iff, #[``SieveTransport.regular]),
    (``SieveTransport.main, #[``UniversalDet.Standard.proposition7, ``Expanded.paper]),
    (``SieveTransport.same, #[``Expanded.paper,``SieveTransport.many,``SieveTransport.patterns,
      ``SieveTransport.words,``SieveTransport.bare,``SieveTransport.classTower]),
    (``SieveTransport.fullPair, #[``SieveTransport.many,``SieveTransport.patterns]),
    (``SieveTransport.gameUA, #[``SieveTransport.minima,``SieveTransport.unique]),
    (``SieveTransport.classTower, #[``SieveTransport.Tower.formula,``Integration.tower]),
    (``SieveTransport.words, #[``SieveTransport.bases_iff]),
    (``SieveTransport.bare, #[``SieveTransport.failure]),
    (``SieveTransport.criterion, #[``SieveTransport.compare_iff,``SieveTransport.product_iff]),
    (``SieveTransport.constructible_iff, #[``SieveTransport.history,``SieveTransport.defSub_iff]),
    (``SieveTransport.exterior, #[``ExteriorHigh.external_i_ii]),
    (``SieveTransport.tree_pair, #[``SieveTransport.path_iff]),
    (``SieveTransport.high, #[``SieveTransport.wf_iff,``SieveTransport.label_graph])]
  for (target,expect) in groups.push (`Packet, #[]) do
    let all := target == `Packet
    if !all then
      unless locals.contains target do throwError "missing {target}"
      let some (.thmInfo d) := env.checked.get.find? target | throwError "no theorem {target}"
      logInfo m!"TYPE {target} {d.type}"
    let mut todo := if all then locals else #[target]
    let mut seen : NameSet := {}
    let mut ax : NameSet := {}
    while let some name := todo.back? do
      todo := todo.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some c := env.checked.get.find? name | throwError "missing {name}"
      todo := todo ++ c.type.getUsedConstants
      match c with
      | .axiomInfo _ =>
        unless #[``propext,``Classical.choice,``Quot.sound].contains name do
          throwError "unexpected axiom {name} in {target}"
        ax := ax.insert name
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .recInfo d =>
        for rule in d.rules do todo := todo ++ rule.rhs.getUsedConstants
      | _ => pure ()
    for dep in expect do
      unless seen.contains dep do throwError "missing dependency {target} on {dep}"
      logInfo m!"DEP {target} {dep}"
    logInfo m!"PASS {target} {seen.size} axioms {ax.toArray}"
  logInfo m!"CHECKED {modules} modules {locals.size} declarations"

