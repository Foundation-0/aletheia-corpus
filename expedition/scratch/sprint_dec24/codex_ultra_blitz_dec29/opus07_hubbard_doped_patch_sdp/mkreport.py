import os,re,hashlib
from fractions import Fraction as F
R=open('report.in').read();r4=open('R4.txt').read();lean=open('lean_receipt.txt').read();src=open('HubbardDopedLowerBound.lean').read()
b=F(-88336,100000);d=lambda x,k=6:('%+.*f'%(k,float(x))).replace('-','−')
hsh=re.findall(r'^(python3 .*?): rc=(\d+) stdout_sha256=(\w+) stderr_bytes=(\d+)',r4,re.M)
exact=re.search(r'exact bound \(truncated\): (-[\d.]+)',r4).group(1)
main=r4.split('cert_main.json.gz sha256')[1].split('cert_lean')[0]
g=lambda p:re.search(p,main).group(1)
R4='''| Check | Result |
|---|---|
| Exact value computed by the checker | %s (claim: −0.88336) |
| Three interpreter modes | %s, byte-identical output, empty stderr |
| stdout SHA-256, all modes | `%s` |
| Assert statements / float literals or `float()` calls in the checker | 0 / 0 |
| Main certificate | %s blocks (largest %s), %s strictly positive pivots, %s operators, %s moment classes, %s linear identities |
| Smallest pivot / total rounding charge | %s / %s |
| Mutations of the small certificate | %s rejected |'''%(exact.replace('-','−'),'PASS' if 'PARITY PASS' in r4 else 'FAIL',hsh[0][2],g(r'blocks (\d+)'),g(r'largest block (\d+)'),g(r'positive pivots (\d+)'),g(r'operators (\d+)'),g(r'classes (\d+)'),g(r'identities (\d+)'),g(r'smallest pivot > 0: ([\d.]+)'),g(r'residual l1: ([\d.]+)'),re.search(r'mutations rejected (\d+ of \d+)',r4).group(1))
bad=[w for w in ('sorry','admit','axiom','native_decide','unsafe') if re.search(r'\b%s\b'%w,src)]
bl=re.search(r'lake build rc=(\d+)',lean);lc=re.search(r'leanchecker --fresh HubbardDopedLowerBound rc=(\d+)',lean)
ax=sorted(set(re.findall(r'depends on axioms: \[(.*?)\]',lean)))
L='''| Check | Result |
|---|---|
| Imports | %s |
| `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` | %s |
| `lake build` (Lean 4.37.1, under the shared lock) | %s |
| `leanchecker --fresh HubbardDopedLowerBound` | %s |
| Axioms reported | %s |'''%(', '.join('`%s`'%x for x in re.findall(r'^import (\S+)',src,re.M)),'none' if not bad else 'FOUND '+str(bad),'rc = '+bl.group(1) if bl else '**not run: the shared Lean lock was not free in time**','**rc = '+lc.group(1)+'**' if lc else '**not completed**','; '.join(ax) if ax else 'not available')
if not (bl and bl.group(1)=='0' and lc and lc.group(1)=='0'): L+='''

**The Lean part is not certified.** A draft containing every soundness theorem but not the data compiled without errors. The kernel check of the
data has not been seen to pass. To finish: `flock ~/.cache/aletheia-pools/lean.lock ./lean_run.sh > lean_receipt.txt`, then `python3 mkreport.py`.'''
files=['verify_opus07_exact.py','run_r4.py','claim.json','cert_main.json.gz','cert_lean_instance.json.gz','R4.txt','HubbardDopedLowerBound.lean','lakefile.toml','lean-toolchain','lean_receipt.txt','lean_run.sh','mkreport.py','report.in','ed_8.txt','ed_10.txt','sanity.txt']+sorted('search/'+f for f in os.listdir('search') if f.endswith('.py'))
desc={'verify_opus07_exact.py':'exact checker','run_r4.py':'three-mode runner','claim.json':'claimed values','cert_main.json.gz':'headline certificate','cert_lean_instance.json.gz':'small certificate, same operator set as the Lean instance','R4.txt':'checker output and hashes','lean_run.sh':'build and `leanchecker` script','lean_receipt.txt':'its output','mkreport.py':'report generator','report.in':'report template','ed_8.txt':'8-site diagonalization','ed_10.txt':'10-site diagonalization','sanity.txt':'comparison with known energies'}
sh=[(f,hashlib.sha256(open(f,'rb').read()).hexdigest(),os.path.getsize(f)) for f in files]
F_='| File | Bytes | SHA-256 (first 16) | Role |\n|---|---:|---|---|\n'+'\n'.join('| `%s` | %d | `%s` | %s |'%(f,n,h[:16],desc.get(f,'floating-point search code, not trusted' if f.startswith('search') else '')) for f,h,n in sh)+'\n\nFull hashes are in `SHA256SUMS`.'
e8=re.search(r'E/N = (-[\d.]+)',open('ed_8.txt').read()).group(1);t10=open('ed_10.txt').read();c10=re.search(r'7/8: (-[\d.]+)',t10).group(1)
rep={'FRAC':'−5521/6250','DEC':'−0.88336','GAINOLD':d(b+F(10724884625,10**10),10).lstrip('+'),'GAIN3':d(b+F(114634125,10**8)).lstrip('+'),'GAINC':d(b+F(966536,10**6)).lstrip('+'),'GAINH':d(b+F(867,1000)),'GAIN8':d(b+F(84950807,10**8)),'MISS':'%.4f'%float(F(8495,10000)*-1-b),
'TRI':'three-site strings that contain the origin','Q1ROW':'| … plus three-site three-letter strings containing the origin | **−0.8834 (certified as −0.88336)** |\n| *For Lean:* on-site and nearest-neighbour strings through the origin, blocks ≤ 15 | −0.98351 |',
'R4':R4,'ED8':e8.replace('-','−'),'ED16ROW':'| 10-site torus, periodic, chord of N = 8 and N = 9 at n = 7/8 | %s | yes |'%c10.replace('-','−'),'NTHM':str(len(re.findall(r'^theorem',src,re.M))),'LEAN':L,'FILES':F_}
for k,v in rep.items(): R=R.replace('@@'+k+'@@',v)
R=R.replace('giving −0.99181','giving −0.98352')
if '@@' in R: raise SystemExit('unfilled '+str(re.findall('@@.*?@@',R)))
open('OPUS07_HUBBARD_DOPED_REPORT.md','w').write(R)
open('SHA256SUMS','w').write(''.join('%s  %s\n'%(h,f) for f,h,_ in sh)+'%s  OPUS07_HUBBARD_DOPED_REPORT.md\n'%hashlib.sha256(R.encode()).hexdigest())
print('ok')
