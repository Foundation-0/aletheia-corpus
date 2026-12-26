import re
A=open('work3/dataA.lean').read(); B=open('work3/dataB.lean').read()
def tab(t,w): return f"def tab{t} : Tables := ⟨rowTab{t}, colTab{t}, valTab{t}, oneIdx{t}, oneVal{t}, {w}⟩\n"
def chk(t,kap):
    ns=re.findall(rf"def (blk{t}\d+)",A if t=='A' else B)
    o="".join(f"theorem {n}_ok : blkOk tab{t} {kap} {n} = true := by decide +kernel\n" for n in ns)
    o+=f"theorem one{t}_ok : oneOk tab{t} one{t} = true := by decide +kernel\ntheorem rest{t}_ok : restOk tab{t} blocks{t} = true := by decide +kernel\n"
    pat="⟨"
    o+=f"theorem blocks{t}_ok : ∀ B, B ∈ blocks{t} → blkOk tab{t} {kap} B = true := by\n  intro B hB\n  simp only [blocks{t}, List.mem_cons, List.not_mem_nil, or_false] at hB\n  rcases hB with "+" | ".join(["h"]*len(ns))+" <;> rw [h]\n"
    o+="".join(f"  · exact {n}_ok\n" for n in ns)
    return o
bodyA='''/-- The combined row of Theorem A is nonpositive after symmetrization. -/
def bodyA (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.ble (ev (fun C => Sym (hrow tabA C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 240 OFF)
/-- Completeness and sign check in one: all admissible colourings of five points. -/
theorem enumA_ok : enum maskA (sortedLeaf bodyA) = true := by decide +kernel
'''
bodyB='''/-- The combined row of Theorem B, with the five-cycle row, is negative after symmetrization. -/
def bodyB (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.blt (Nat.add (ev (fun C => Sym (hrow tabB C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 4 tauB))
    (Nat.add (Nat.mul 240 OFF)
      (Nat.mul (Nat.mul 200 tauB) (ev (fun C => Sym (walk C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34)))
theorem enumB_ok : enum maskB (sortedLeaf bodyB) = true := by decide +kernel
'''
open('work3/dA.lean','w').write("\n/-! ## Certificate data for Theorem A -/\n\n"+A+tab('A',14)+chk('A',49)+bodyA)
open('work3/dB.lean','w').write("\n/-! ## Certificate data for Theorem B -/\n\n"+B+tab('B',16)+f"def tauB : Nat := {497206*1024}\n"+chk('B',25)+bodyB)
