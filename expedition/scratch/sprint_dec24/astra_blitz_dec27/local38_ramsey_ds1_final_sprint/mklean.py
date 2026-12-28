from pathlib import Path
D=Path('deliverable')
L=D/'lean'
W=Path('w/../deliverable/lean')
(L/'lean-toolchain').write_text((W/'lean-toolchain').read_text())
(L/'lakefile.toml').write_text('name = "bounds"\nversion = "1.0.0"\ndefaultTargets = ["Bounds"]\n\n[[lean_lib]]\nname = "Bounds"\n')
s=(W/'Search.lean').read_text().split('def JJ ')[0]
s+='end Check\n'
u=(W/'Three.lean').read_text()
s+='\nnamespace Three'+u.split('namespace Three')[1].split('def tiny')[0]
s+='''def squares (n : Nat) (g : Graph) :=
  all (fun i => all (fun j => Nat.beq i j ||
    short (keep (g j) (keep (g i) (vertices n)))) (vertices n)) (vertices n)

'''
s+=u[u.index('def Square '):u.index('def Pair ')]
s+=u[u.index('theorem dropEq'):u.index('theorem pairOK')].replace('pairTest n g true','squares n g')
s+='''end Three

open Check Three
set_option Elab.async false

-- The parameter is the claimed lower bound. The host has one fewer vertex.
def KJLower (m k bound : Nat) := ∃ g : Graph, Simple (bound-1) g ∧
  Complete g m (bound-1) ∧ Near (complement g) k (bound-1)

def ThreeLower (p q r : Nat → Graph → Prop) (bound : Nat) :=
  ∃ a b c : Graph, Paint (bound-1) a b c ∧
    p (bound-1) a ∧ q (bound-1) b ∧ r (bound-1) c

def K (k n : Nat) (g : Graph) := Complete g k n
def J (k n : Nat) (g : Graph) := Near g k n

'''
def proof(t,g,n,key):
 d=int(t[1])-(2 if t[0]=='J' else 0)-1
 b='true' if t[0]=='J' else 'false'
 h='Near' if t[0]=='J' else 'Complete'
 r=''
 arg='rfl'
 for i in range(n):
  r+=f'private theorem {key}{i} : row {g} {b} 0 {d} {n} {i} = true := by decide +kernel\n'
  arg=f'addRow {key}{i} (\n  {arg})'
 r+=f'theorem {key} : {h} {g} {t[1]} {n} :=\n  assemble (d := {d}) (noCut _) (\n  {arg})\n'
 return r
cases=[('six','5-6.1',['K6','J6']),('squareJ','NCC6_25',['C4','C4','J6']),('triangleJ','NTT5_30',['K3','K3','J5']),('squareFive','CC5_24',['C4','C4','K5']),('squareSix','CC6_30',['C4','C4','K6'])]
for name,file,colors in cases:
 rows=Path(file).read_text().splitlines()
 (D/'witnesses'/(name+'.txt')).write_text('\n'.join(rows)+'\n')
 n=len(rows)
 s+=f'namespace {name}\n'
 for i,g in enumerate('a' if name=='six' else 'abc'):
  data=sum(1<<j for j,z in enumerate(''.join(rows)) if z==str(i))
  s+=f'def mask{g} : Nat := {data}\ndef {g} := adj {n} mask{g}\n'
 if name=='six':
  s+='''def b := nonedge 58 maska
theorem valid : reflected 58 maska = true := by decide +kernel
'''
  s+=proof('K6','a',58,'left')+proof('K5','b',58,'right')
  s+='''theorem ramsey_K6_J6 : KJLower 6 6 59 :=
  ⟨a, simple valid, left, weaken valid (d := 4) right⟩
#print axioms ramsey_K6_J6
'''
 else:
  s+=f'''theorem valid : Paint {n} a b c :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
  for g,t in zip('abc',colors):
   if t=='C4':s+=f'theorem ok{g} : Square {n} {g} := squareOK (by decide +kernel)\n'
   else:s+=proof(t,g,n,'ok'+g)
  key='ramsey_'+'_'.join(colors)
  args=' '.join('Square' if c=='C4' else f'({c[0]} {c[1]})' for c in colors)
  s+=f'''theorem {key} : ThreeLower {args} {n+1} :=
  ⟨a,b,c,valid,oka,okb,okc⟩
#print axioms {key}
'''
 s+=f'end {name}\n\n'
(L/'Bounds.lean').write_text(s.rstrip()+'\n')
