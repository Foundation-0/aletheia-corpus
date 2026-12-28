from pathlib import Path
import json
s=Path('spectrum/Spectral.lean')
base=s.read_text().split('-- Numerical certificates')[0]
pieces=['-- Numerical certificates\n']
data=[]
bounds={}
def produce(N,U,V,Z,M,rule,child=None):
    key=(N,U,V,Z,M)
    if key in bounds:return bounds[key]
    name=f'group{len(bounds)}'
    bounds[key]=name
    term=f'theorem {name} : T {N} {U} {V} {Z} {M} := by\n  intro β inst ps qs C\n  exact '
    if rule=='moment':
        k,l=(M+1)*U//N,(M+1)*Z//V
        term+=f'doubleCount (n := {N}) (u := {U}) (v := {V}) (z := {Z}) (m := {M}) {k} {l} (by decide) (by decide)'
    elif rule=='base':
        term+=f'enough {U} {V} {N} {Z} (by decide)'
    elif rule=='reverse':
        term+=f'reverse {child}'
    else:
        A=U if rule=='one' else N-U
        B=next(k[-1] for k,v in bounds.items() if v==child)
        term+=f'sliceT (n := {N}) (u := {U}) (v := {V}) (z := {Z}) (b := {B}) (m := {M}) {str(rule=="one").lower()}\n    {child} (by change ∀ a : Int, a*{A} ≤ {N*B} → a ≤ {M}; omega)'
    pieces.append(term+' ps qs C\n')
    data.append([name,*key,rule,child])
    return name
P=produce
a=P(5,2,23,4,8,'moment')
a=P(6,2,23,4,12,'zero',a)
a=P(7,2,23,4,16,'zero',a)
a=P(23,4,7,2,16,'reverse',a)
a=P(24,5,7,2,76,'one',a)
P(7,2,24,5,76,'reverse',a)
a=P(6,1,24,3,1,'base')
a=P(7,2,24,3,3,'one',a)
a=P(24,3,7,2,3,'reverse',a)
a=P(25,4,7,2,18,'one',a)
a=P(26,5,7,2,93,'one',a)
P(7,2,26,5,93,'reverse',a)
for w,v,steps in [(11,18,[8,32,96,240,528]),(11,19,[9,36,108,270,594]),(12,18,[8,36,120,330,792]),(12,19,[10,45,150,412,988]),(12,20,[12,54,180,495,1188])]:
    if w==12 and v==19:
        a=P(8,7,19,5,10,'zero',P(7,7,19,5,9,'moment')) if False else P(8,7,19,5,10,'moment')
    else:
        a=P(w-4,w-5,v,5,steps[0],'moment')
    for j,r in enumerate(steps[1:],1):
        a=P(w-4+j,w-5,v,5,r,'zero',a)
duals=[]
for line in Path('params').read_text().splitlines():
    n,w,m,r=map(int,line.split()[:4])
    *co,fee=json.loads('['+line.split('[')[1].split(']')[0]+']')
    diag,cap=map(int,line.split(']')[1].split())
    t=bounds[w,w-5,n-w,5,cap]
    duals.append(dict(n=n,w=w,m=m,constant=r,coeff=co,fee=fee,diag=diag,group=t))
    name=f'A{n}_10_{w}'
    terms=', '.join(f'({j}, {a})' for j,a in enumerate(co,1))
    eqs=' ∨ '.join('i = '+str(j) for j in range(5,w+1))
    pieces.append(f'''theorem bound{n}_{w} : Bound {n} {w} {m} := by
  intro β inst ps C
  apply dual (n := {n}) (w := {w}) (r := {r}) (fee := {fee})
    (diag := {diag}) (b := {cap}) (m := {m})
    [{terms}]
    {t} (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : {eqs} := by omega
    rcases cases' with {' | '.join(['rfl']*(w-4))} <;> decide +kernel
  · intro z; omega

theorem {name} : Result {n} {w} {m} :=
  fun C => bound{n}_{w} (List.finRange {n}) C rfl

#print axioms {name}
''')
pieces.append('''theorem A34_10_8 : Result 34 8 578 := by
  intro C
  apply fromT (n := 34) (w := 8) (m := 578) _ (List.finRange 34) C rfl
  intro β inst ps qs X
  exact sliceT (n := 34) (u := 8) (v := 0) (z := 0) (b := 136) (m := 578) true
    (asT bound33_7) (by change ∀ a : Int, a*8 ≤ 4624 → a ≤ 578; omega) ps qs X

#print axioms A34_10_8
end Spectral
''')
s.write_text(base+'\n'.join(pieces))
Path('deliverable/data/duals.json').write_text(json.dumps(dict(groups=data,certificates=duals),indent=2)+'\n')
