from pathlib import Path
import os,re,subprocess as sp,sys
W=Path(os.environ['W'])
L=os.environ['L']
name='GlobalParityConjectureDraft'
s=(W/(name+'.lean')).read_text()
headers=re.findall(r'^theorem (\w+) :\s*(.*?) := by',s,flags=re.M|re.S)
assert len(headers)==13
draft='CheckGlobalParity' if '--endpoint' in sys.argv else name
a='import '+draft+'\nopen Math0.GlobalParity\n'
if draft==name:
 a+='variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic]\n'
 for n,t in headers:a+='#check (@'+n+' E e : '+' '.join(t.split())+')\n'
else:
 for n,t in headers:a+='#check @'+n+'\n'
for n,t in headers:a+='#print axioms '+n+'\n'
Path(draft+'Audit.lean').write_text(a)
with open(draft+'Audit.log','w') as log:
 rc=sp.call([L,'-j2','-DautoImplicit=false','-DwarningAsError=true','-o',draft+'Audit.olean',draft+'Audit.lean'],stdout=log,stderr=sp.STDOUT)
if rc:sys.exit(rc)
out=' '.join(Path(draft+'Audit.log').read_text().split())
for n,t in headers:
 assert "'Math0.GlobalParity."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in out, n
print(draft,len(headers),'signatures and axiom reports OK')
