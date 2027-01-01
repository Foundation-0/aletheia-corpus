import CheckIntegrated
import TransportParameters

open UniversalDet SieveTransport ZFSet
example {D W : Z} (m : ModelsZF W) (d : ModelsZF D) (s : D ⊆ W) :
    Unified.SequenceGames D W ↔
    Sieve.listClosure (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.allWinners (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.payoffClosure (Sieve.inside W) (Sieve.inside D) (Sieve.ODseq (Sieve.inside W)) ∧
    Sieve.ordinalGames (Sieve.inside W) (Sieve.ODseq (Sieve.inside W)) :=
  sequence_iff m d s
example {W : Z} (m : ModelsZF W) :
    Sieve.ordinalGames (Sieve.inside W) (Sieve.OD (Sieve.inside W)) ↔ UniversalOD W :=
  universal_iff m

#print axioms SieveTransport.sequence_iff
#print axioms SieveTransport.odseq_iff
#print axioms SieveTransport.universal_iff
#print axioms SieveDelivery.statements
#print axioms SieveDelivery.realization

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut locals := #[]
  let mut modules : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if n == `TransportParameters then
      modules := modules + 1
      locals := locals ++ data.constNames
      logInfo m!"MODULE {n} {data.constNames.size}"
  let groups : Array (Name × Array Name) := #[
    (``SieveTransport.sequence_iff, #[``SieveTransport.odseq_iff,``SieveTransport.seq_iff,
      ``SieveTransport.determined_iff,``SieveTransport.referee_iff,``SieveTransport.ordinary_iff]),
    (``SieveTransport.odseq_iff, #[``SieveTransport.sat_encode,``SieveTransport.out1]),
    (``SieveTransport.universal_iff, #[``SieveTransport.od_iff,``SieveTransport.determined_iff])]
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

