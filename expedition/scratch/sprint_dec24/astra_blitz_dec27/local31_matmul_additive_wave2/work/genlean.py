from pathlib import Path
D=Path('deliverable')
def definition(name):
 lines=iter((D/'data'/(name+'.txt')).read_text().splitlines())
 t=[]
 for _ in range(15):
  row=next(lines).split()
  t.append('⟨'+', '.join(str([{'0':0,'-':-1,'+':1}[i] for i in x]) for x in row)+'⟩')
 s='\ndef '+name+' : Scheme where\n  terms := [\n    '+',\n    '.join(t)+']\n'
 for label in ('left','right','finish'):
  size=int(next(lines));g=[tuple(map(int,next(lines).split()))for _ in range(size)]
  picks=list(map(int,next(lines).split()))
  s+='  '+label+' := ⟨[\n    '+',\n    '.join(', '.join(map(str,g[i:i+6])) for i in range(0,size,6))+'],\n    '+str(picks)+'⟩\n'
 return s
def theorems(n,b,c,a,z):
 prefix=f'''
theorem {n}_identity : Identity {n} {b} :=
  fromCoordinates _ _ (by decide +kernel)

theorem {n}_program : implements {n} {b} = true := by decide +kernel

theorem {n}_products : {n}.terms.length = 15 := by decide +kernel

theorem {n}_additions : cost {n} = {c} ∧ additions {n} = {a} := by decide +kernel

theorem {n}_nonzeros : nonzeros {n} = {z} := by decide +kernel
'''
 return prefix
defs=thms=''
for n,b,c,a,z in [('integer','false',(13,13,21),47,115),('binary','true',(12,12,20),44,122),('published','false',(12,15,21),48,108)]:
 defs+=definition(n)
 thms+=theorems(n,b,c,a,z)
s=Path("start").read_text()+defs+thms+"""
theorem published_distinct : distinctSums published = (12, 15, 15) := by decide +kernel

theorem published_binary : Identity published true :=
  fromCoordinates _ _ (by decide +kernel)
"""
s+='\n'+''.join('#print axioms '+l.split()[1]+'\n' for l in s.splitlines() if l.startswith('theorem '))+'\nend Symmetric\n'
(D/'lean'/'Symmetric.lean').write_text(s)
