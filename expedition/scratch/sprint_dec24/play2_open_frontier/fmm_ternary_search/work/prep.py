import json,subprocess,sys,re
from pathlib import Path
from fractions import Fraction as F
t=Path(Path('tmpdir').read_text().strip())
out=Path('deliverable')
def get(path):
 return subprocess.check_output(['git','-C',t/'fastmatrixmultiplication','show','HEAD:'+path])
def save(name,n,ring,rows,trans,ref):
 def pack(x):
  x=F(x)
  return int(x) if x.denominator==1 else str(x)
 a,b,c=n
 if trans:rows[2]=[[w[i*c+j] for j in range(c) for i in range(a)] for w in rows[2]]
 obj=dict(shape=n,ring=ring,rank=len(rows[0]),source=ref,**{k:[list(map(pack,row)) for row in r] for k,r in zip('UVW',rows)})
 (out/'schemes'/f'{name}.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
def upstream(name,ref,ring):
 d=json.loads(get(ref) if not ref.startswith('http') else (t/ref.split('/')[-1]).read_bytes())
 save(name,d['n'],ring,[d[x] for x in 'uvw'],False,ref)
(out/'LICENSE.Perminov').write_bytes(get('LICENSE'))
ranks={}
for line in (t/'ranks.md').read_text().splitlines():
 if line.startswith('|') and 'x' in line:
  f,*r=[x.strip(' `') for x in line.split('|')[1:5]]
  ranks[f.replace('x','')]=list(map(int,r))
digest={''.join(map(str,r['format'])):r['rank'] for r in json.load(open(t/'digest'))['entries']}
table=['format,Perminov_ZT,Perminov_Z,Perminov_Q,Lille,coverage_F2,best_ZT,best_Z,best_Q,best_F2']
for s in '245 255 256 266 268 277 336 337 338 345 346 347 355 444 445 455'.split():
 zt,z,q=ranks[s]
 f='x'.join(s)
 cov=int(re.search(r'⟨'+','.join(s)+r'⟩.*?✓ (\d+)',(t/'coverage').read_text())[1])
 table.append(','.join(map(str,[f,zt,z,q,digest[s],cov,zt,z,min(q,digest[s]),min(z,cov,60 if s=='445' else 100)])))
 ref=f'schemes/results/ZT/{f}_m{zt}_ZT.json'
 if s in ['256','445']:ref=f'schemes/known/alpha_evolve/{f}_m{zt}_mod0.json'
 if s in ['455','355']:ref=f'schemes/known/alpha_tensor/{f}_m{zt}_ZT.json'
 upstream('t'+s,ref,'ZT')
 if z<zt:upstream('z'+s,f'schemes/known/avivorly/{f}_m{z}_Z.json','Z')
(out/'results/records.csv').write_text('\n'.join(table)+'\n')
for s,file in [('444','oblique/base/4x4x4_m48_201.json'),('336','products/base/3x3x6_m40_DPS-accurate.json'),('347','oblique/base/3x4x7_m63_rational.json')]:
 upstream('q'+s,'https://github.com/gsidebottom/mat_mul/blob/a39a5b6cb900de9a6f461277a1b99b5418b37bcd/'+file,'Q')
for s in ['f444','c3','optf444','atgl','path47','f445','optf445','q444']:
 path=next(Path('../..').glob('astra_blitz2_dec27/local49*/deliverable/seeds/'+s+'.fac'))
 head,*lines=path.read_text().splitlines()
 a,b,c,_,mod,r,scale=map(int,head.split())
 rows=[[],[],[]]
 for line in lines[:r]:
  v=[F(int(x),scale if j>=a*b+b*c else 1) for j,x in enumerate(line.split())]
  for l,x in zip(rows,[v[:a*b],v[a*b:a*b+b*c],v[a*b+b*c:]]):l.append(x)
 save('b_'+s if mod else 'q444b',[a,b,c],'F2' if mod else 'Q',rows,True,s+'.fac')
