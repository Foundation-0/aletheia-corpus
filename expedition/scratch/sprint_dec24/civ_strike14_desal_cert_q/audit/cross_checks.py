import json,ast,importlib.util
from fractions import Fraction as Q
from pathlib import Path
d=Path('deliverable')
def want(p):
 if not p: raise RuntimeError("failed cross-check")
def mod(name):
 m=importlib.util.spec_from_file_location(name,d/(name+'.py'))
 v=importlib.util.module_from_spec(m)
 m.loader.exec_module(v)
 return v
e=mod('desal_engine')
v=mod('verify_desal_certs')
for path in d.glob("*.py"):
 src=path.read_bytes()
 tree=ast.parse(src)
 want(not any(isinstance(node,ast.Assert) for node in ast.walk(tree)))
 want(not any(isinstance(node,ast.Name) and node.id in ('float','complex') for node in ast.walk(tree)))
 want(not any(isinstance(node,ast.Constant) and type(node.value) not in (int,bool,str,bytes,type(None)) for node in ast.walk(tree)))
 want(b"math.exp" not in src)
 print('hygiene',path)
for i in range(257):
 x=Q(3*i,512)
 t=y=Q(1)
 for j in range(1,45):
  t=t*x/j
  y+=t
 tail=t*x/(45-x)
 for s in (1,-1):
  a,b=(y,y+tail) if s==1 else (1/(y+tail),1/y)
  l,h=e.exp_pair(x*s)
  want(l<=a<=b<=h)
  want(v.exponential(s*x,False)<=a<=b<=v.exponential(s*x,True))
 q=4+Q(6*i,256)
 for l,h in (e.power78(q),(v.flow_factor(q,False),v.flow_factor(q,True))):
  want(l**8 <= (q/8)**7 <= h**8)
print('514 exponentials and 257 roots per implementation passed direct rational checks')
D=2**24
a,b,c,f=[json.loads(path.read_bytes())['body'] for path in sorted((d/'certs').glob('*.json'))]
one=a['average']
want(Q(one['textbook']['cw']) < 62 and Q(one['textbook']['ndp'])>11)
want(one['cell']['cw'][0][-1]>83*D and one['cell']['J'][0][0]>33*D and e.ceiling(Q(31))==Q(406679,5000))
want(a['exit_check']['cell']['J'][0][0]>28*D)
want([b['rays'][k]['relative_width'] for k in ('combined','salinity','temperature','px_mixing')]==['7/5344','1/758','7/4609','7/6157'])
want(b['rays']['combined']['safe_to']=='167/256' and b['rays']['combined']['unsafe_from']=='5351/8192')
x,y=[c['cells'][key] for key in ('uniform','staged_booster')]
want(len(x)==len(y)==649)
want(28-max(Q(max(m['J'][1]),D) for m in x)==Q(2849,8388608))
want(max(max(m['J'][1]) for m in y)<25*D)
want(min(Q(m['J'][0][0]-n['J'][1][0],D) for m,n in zip(x,y))==Q(24052925,8388608))
want(max(Q(m['sec'][1],D) for m in y)==Q(17326001,8388608))
want(c['points']['uniform_cold']['cell']['sec'][0]==36967759)
want(min(1-Q(n['sec'][1],m['sec'][0]) for m,n in zip(x,y))>=Q(350837,8388608)>Q(4,100))
want(c['claims']['nominal_cut_booster']=='265273/4194304' and c['claims']['worst_case_cut_booster']=='131371/2097152')
for key,gap,target in [('nominal',('11968073/209715200','11968323/209715200'),'377/200'),('cold_saline',('68461907/1048576000','68463157/1048576000'),'1993/1000')]:
 w=f['points'][key]
 want(w['floor']==target)
 want([(Q(n,D)-Q(target)) for n in w['design']['cell']['sec']]==list(map(Q,gap)))
 want(Q(gap[1])*30<Q(target))
 want(w['design']==c['points']['staged_booster_'+key.split('_')[0]])
want(f['points']['nominal']['analytic']['sec']=='29119371/16777216')
want(f['points']['nominal']['analytic']['gibbs']=='2176271/2097152')
for p in d.glob("*.md"):
 t=p.read_text()
 want('/home/' not in t and chr(8212) not in t)
 if p.name!='PROOF.md':want(len(t.splitlines())<=40)
print('findings bounds and identical design records passed')
