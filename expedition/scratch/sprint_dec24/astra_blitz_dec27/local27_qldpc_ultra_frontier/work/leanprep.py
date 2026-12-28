from pathlib import Path
import re
p=Path('work')
def load(n):return (p/n).read_text()
s=load('structure')+load('finish')
s=s.replace('theorem walkSound','def iterate (f : Nat → Nat) (x : Nat) : Nat → Nat\n  | 0 => x\n  | m+1 => f (iterate f x m)\n\ntheorem walkSound').replace('Nat.rec x (fun _ y => f y)', 'iterate f x').replace('Nat.rec (f x) (fun _ y => f y)','iterate f (f x)')
s+="""
theorem orbitSound (n p b d : Nat) (a h : List Nat) (v : Nat)
    (cert : orbit n p b d a h v = true) :
    ∀ i, i < p → logical n d a h (iterate (spin p b) v i) = true := by
  unfold orbit at cert
  dsimp only at cert
  obtain ⟨he,hv⟩ := (Bool.and_eq_true _ _).mp cert
  have eq := beq_iff_eq.mp he
  exact walkSound _ _ _ _ (fun h0 => (bne_iff_ne.mp hv) (eq.symm.trans h0))

"""
parts=s.split('end Search')
s=''
for i,part in enumerate(parts):
 s+=part+'\n'+''.join('#print axioms '+n+'\n' for n in re.findall(r'^theorem (\w+)',part,re.M))
 if not i:s+='end Search\n'
Path('deliverable/lean/CyclicChecks.lean').write_text(load('preamble')+s+'\n-- BEGIN DATA\nend CyclicChecks\n')
