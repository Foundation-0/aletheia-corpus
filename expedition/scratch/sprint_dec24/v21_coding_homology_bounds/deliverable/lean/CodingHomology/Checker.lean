import CodingHomology.Checker.Graphs
/-
All kinds of certificates under one roof: an empty list of faults implies the claim.
-/
namespace CodingHomology

inductive Certificate where
  | code (c : CodeCert)
  | dual (c : DualCert)
  | selfDual (c : SelfDualCert)
  | weights (c : WeightsCert)
  | decode (c : DecodeCert)
  | perfect (c : PerfectCert)
  | optimal (c : OptimalCert)
  | excluded (c : ExcludedCert)
  | maximal (c : MaximalCert)
  | complex (c : ComplexCert)
  | distance (c : DistanceCert)
  | nontrivial (c : NontrivialCert)
  | filling (c : FillingCert)
  | basis (c : BasisCert)
  | clash (c : ClashCert)
  | product (c : ProductCert)
  | fourCycle (c : FourCycleCert)
  | oneRound (c : OneRoundCert)
  | stall (c : StallCert)
  | uniform (c : UniformCert)
  | plane (c : PlaneCert)
  | regular (c : RegularCert)
  | minor (c : MinorCert)

namespace Certificate

def faults : Certificate → List Tag
  | code c => c.faults
  | dual c => c.faults
  | selfDual c => c.faults
  | weights c => c.faults
  | decode c => c.faults
  | perfect c => c.faults
  | optimal c => c.faults
  | excluded c => c.faults
  | maximal c => c.faults
  | complex c => c.faults
  | distance c => c.faults
  | nontrivial c => c.faults
  | filling c => c.faults
  | basis c => c.faults
  | clash c => c.faults
  | product c => c.faults
  | fourCycle c => c.faults
  | oneRound c => c.faults
  | stall c => c.faults
  | uniform c => c.faults
  | plane c => c.faults
  | regular c => c.faults
  | minor c => c.faults

def Claim : Certificate → Prop
  | code c => c.Claim
  | dual c => c.Claim
  | selfDual c => c.Claim
  | weights c => c.Claim
  | decode c => c.Claim
  | perfect c => c.Claim
  | optimal c => c.Claim
  | excluded c => c.Claim
  | maximal c => c.Claim
  | complex c => c.Claim
  | distance c => c.Claim
  | nontrivial c => c.Claim
  | filling c => c.Claim
  | basis c => c.Claim
  | clash c => c.Claim
  | product c => c.Claim
  | fourCycle c => c.Claim
  | oneRound c => c.Claim
  | stall c => c.Claim
  | uniform c => c.Claim
  | plane c => c.Claim
  | regular c => c.Claim
  | minor c => c.Claim

/-- **Accepted certificates prove their claims.** -/
theorem sound : ∀ {c : Certificate}, c.faults = [] → c.Claim
  | code c, h => c.sound h
  | dual c, h => c.sound h
  | selfDual c, h => c.sound h
  | weights c, h => c.sound h
  | decode c, h => c.sound h
  | perfect c, h => c.sound h
  | optimal c, h => c.sound h
  | excluded c, h => c.sound h
  | maximal c, h => c.sound h
  | complex c, h => c.sound h
  | distance c, h => c.sound h
  | nontrivial c, h => c.sound h
  | filling c, h => c.sound h
  | basis c, h => c.sound h
  | clash c, h => c.sound h
  | product c, h => c.sound h
  | fourCycle c, h => c.sound h
  | oneRound c, h => c.sound h
  | stall c, h => c.sound h
  | uniform c, h => c.sound h
  | plane c, h => c.sound h
  | regular c, h => c.sound h
  | minor c, h => c.sound h

end Certificate

end CodingHomology
