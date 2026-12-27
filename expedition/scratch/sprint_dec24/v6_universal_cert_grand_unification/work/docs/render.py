import json,re,sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
D=Path('../../deliverable'); src=(D/'lean/UniversalCertUnification.lean').read_text().split('\n')
line={}; ns=[]; named=0
for i,l in enumerate(src,1):
    m=re.match(r'namespace (\S+)',l)
    if m: ns.append(m[1])
    m=re.match(r'end (\S+)',l)
    if m and ns and ns[-1]==m[1]: ns.pop()
    m=re.match(r'(theorem|def|structure|abbrev|inductive) ([^\s:({\[]+)',l)
    if m:
        named+=m[1]=='theorem'
        full='.'.join(ns[1:]+[m[2]])
        if full in line: sys.exit('duplicate '+full)
        line[full]=i
line['every_bound_fits']=line['UniversalCert.every_bound_fits']
r=json.loads((D/'receipt.json').read_text())
acc,rej=r['genuine_accepted'],r['tampered_rejected']
names={'grid':'Grid','lattice':'Lattice','desalination':'Desalination','battery':'Battery','catalysis':'Catalysis','divertor':'Divertor','generic':'Reachability'}
ex={'grid':['gridLeakAboveLoss','gridNegativeDamping'],'lattice':['latticeStiffnessForModulus','latticeTwoAxes'],'desalination':['ledgerPerpetual','areaTooSmall'],
 'battery':['pulseGarnet','derateBypassed'],'catalysis':['averagePulsed','volcanoReversed'],'divertor':['blendOvershare','foldOneRule'],'generic':['reversedOscillator','alignedGradients']}
ch={t['certificate']:t['change'] for t in r['tampered']}
table='\n'.join(f"| {names[d]} | {r['domains'][d]['accepted']} | {r['domains'][d]['rejected']} | {ch[a]}; {ch[b]} |" for d,(a,b) in ex.items())
c=r['composition']
v=dict(named=named,acc=acc,rej=rej,total=acc+rej,minrej=min(x['rejected'] for x in r['domains'].values()),checks=r['concrete_checks'],table=table,
 lean=(D/'lean/lean-toolchain').read_text().strip().split(':v')[1],T=c['transferred_margin'],Tdec=f"{float(F(c['transferred_margin'])):.5f}",ceil=c['budget_ceiling'],
 ceildec=f"{float(F(c['budget_ceiling'])):.4f}",splits=c['splits_tried'])
used=set()
def sub(m):
    k=m[1]
    if m[0].startswith('L{'):
        if k not in line: sys.exit('no such name '+k)
        used.add(k); return f"L{line[k]}"
    if k in v: return str(v[k])
    sys.exit('unknown '+k)
for f in ('README.md','FINDINGS.md','UNIVERSAL_CERT_UNIFICATION_REPORT.md'):
    t=re.sub(r'L?\{([A-Za-z_0-9.₂]+)\}',sub,Path(f).read_text())
    (D/f).write_text(t); print(f,len(t.split('\n'))-1,'lines')
print(named,'theorems',len(used),'anchors')
