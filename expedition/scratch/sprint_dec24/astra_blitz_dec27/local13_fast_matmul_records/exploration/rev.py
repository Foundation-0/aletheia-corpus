s=open('check/Skew.lean').read()
s=s[:s.index('def wire')]+'''-- New wires are pushed at the head of a reversed tape.
def wire (width : Nat) (xs : List Int) (i : Int) : Int :=
  let x := xs.getD (width - i.natAbs) 0
  if i < 0 then -x else x

def run (s : Stage) (xs : List Int) : List Int :=
  let ys := s.gates.zipIdx.foldl (fun a g =>
    let read := wire (xs.length + g.2) a
    (read g.1.1 + read g.1.2) :: a) xs.reverse
  s.outputs.map (wire (xs.length + s.gates.length) ys)

'''+s[s.index('def good'):]
s=s[:s.index('end Skew')]+open('arb.inc').read()+'''
#print axioms wellFormed
#print axioms productCount
#print axioms additionCount
#print axioms height
#print axioms support
#print axioms tensorIdentity
#print axioms multiply
end Skew
'''
open('check/Rev.lean','w').write(s)
