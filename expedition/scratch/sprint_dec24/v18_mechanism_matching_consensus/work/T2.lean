import MechanismConsensus.Reader
namespace MechanismConsensus
open Raw
def cyc : Raw := .obj [("kind", .text "cycle"), ("alternatives", .int 3), ("ballots", .list [.list [.int 0, .int 1, .int 2], .list [.int 1, .int 2, .int 0], .list [.int 2, .int 0, .int 1]]), ("cycle", .list [.int 0, .int 1, .int 2])]
theorem a : cyc.verdict = .accepted := by decide +kernel
theorem b : (Raw.obj [("kind", .text "cycle"), ("kind", .int 3)]).verdict = .refused .duplicateKey := by decide +kernel
theorem c : (Raw.obj [("kind", .text "trade"), ("valueLow", .int 2), ("valueHigh", .frac 9 2), ("costLow", .int 1), ("costHigh", .int 3), ("deficit", .frac 3 2)]).verdict = .rejected [.deficitMismatch] := by decide +kernel
#print axioms a
#print axioms accepted_claim
