import MechanismConsensus.Checker
namespace MechanismConsensus
def N : Option Bool := none
def T : Option Bool := some true
def a0 : Vector (Option Bool) 3 := #v[N,N,N]
def a1 : Vector (Option Bool) 3 := #v[N,N,T]
def c : AttackCert 3 := ⟨1, [0], #v[false,false,true],
  [#v[a0,a0,a0],#v[a0,a0,a0],#v[a1,a0,a0],#v[a1,a0,a0],#v[a1,a0,a0],#v[a0,a0,a0]], 2, 1⟩
theorem t : c.faults = [] := by decide +kernel
end MechanismConsensus
