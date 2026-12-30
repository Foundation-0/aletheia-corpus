"""write OPUS21_MOTT_CURVE_REPORT.md from the claims, the verifier module and the R4 logs"""
import json,hashlib,re,os,sys
sys.dont_write_bytecode=True
import importlib.util as iu
from fractions import Fraction as F
W=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
s=iu.spec_from_file_location('v',W+'/verify_mott_curve.py');v=iu.module_from_spec(s);s.loader.exec_module(v)
out=open(W+'/verify_run1.log').read();fin=open(W+'/search/log/r4.txt').read().split('\n')
ed=open(W+'/ed_run1.log').read()
o=[];p=o.append
P={F(0):v.free_energy_lower()};P.update({u:c[2] for u,c in v.CLAIMS.items()});S={k:c[2] for k,c in v.OCCUPANCY.items()}
blk={}
for part in re.split(r'\n   (?=U = |ground states at)',out.split('3. exact lower bounds')[1].split('\n4. ')[0])[1:]:
    m=re.search(r'(\d+) orbits E\(D\) c_r, (\d+) spin-triplet',part);w=re.search(r'(\d+) Pauli \(Ward\) rows',part);st=re.search(r'(\d+) stationarity rows',part);mu=re.search(r'mutations: (\d+) of (\d+)',part);wi=re.search(r'window (\d+)',part)
    blk[part.split('\n')[0]]=(m[1],m[2],w[1],st[1] if st else '0',mu[1]+'/'+mu[2],wi[1])
bl=lambda u:blk['U = %s'%u] if not isinstance(u,tuple) else blk['ground states at U = %s, objective hopping + V * double occupancy with V = %s'%u]
total=re.search(r'PASS: (\d+) certificates, (\d+) mutations rejected',out)
p('# Half-filled square-lattice Hubbard model, n = 1, t\' = 0: certified energy curve and double occupancy\n')
p('Scope: pure-lean track, search and exact Python verification phase. No `lean`, `lake` or `leanchecker` was run.\n')
p('Convention: h_std = -sum_<xy>,s (c+_x c_y + h.c.) + U sum n_up n_dn, t = 1, energies per site of the infinite lattice. e_std = e_PH + U/4 at n = 1.\n')
p('## 1. Energy lower bounds (exact rational; the table uses no stationarity)\n')
p('| U | e_std(U) >= (decimal rounded down) | Han K=7 | gain over Han | AFQMC | gap to AFQMC | target | orbits (fermion + triplet) | Ward rows | mutations |');p('|---|---|---|---|---|---|---|---|---|---|')
T={2:'-1.208',4:'-0.900',6:'-0.692',12:'-0.390'}
for u,(f,sha,B) in v.CLAIMS.items():
    b=bl(u);h=v.HAN.get(u);a=v.AFQMC.get(u)
    p('| %s | %s | %s | %s | %s | %s | %s | %s + %s | %s | %s |'%(u,v.down(B,15),h[0] if h else 'none published',v.down(B-F(h[0]),6) if h else 'n/a',a[0] if a else 'n/a',v.up(F(a[0])-B,6) if a else 'n/a',('%s %s'%(T[u],'met' if B>=F(T[u]) else 'NOT met')) if u in T else 'n/a',b[0],b[1],b[2],b[4]))
p('\nExact fractions:\n')
for u,(f,sha,B) in v.CLAIMS.items():
    Q=B-u/4;p('- U = %s: e_std >= `%d/%d`; e_PH >= `%d/%d` = %s'%(u,B.numerator,B.denominator,Q.numerator,Q.denominator,v.down(Q,15)))
p('- U = 0: e_std(0) = -16/pi^2 >= `%d/%d` = %s (from pi > 3141592653589793/10^15, proved with Machin\'s formula)'%(P[0].numerator,P[0].denominator,v.down(P[0],15)))
p('\nU = 8 is the earlier 150 + 39 orbit certificate (`cert_fF150.json.gz`), copied here byte for byte and checked again. U = 12: Han\'s Table 2 stops at U = 8 and the literature notes in this directory list no other bound; I made no independent literature search.\n')
for (w,x),y in S.items():
    if w==x: p('Additional bound for U = %s that uses stationarity rows <[H_U, X]> = 0, as Han\'s bootstrap does: e_std(%s) >= %s (`%d/%d`), %s above Han. It holds for ground states only and is not used in the curve of section 2.\n'%(w,w,v.down(y,15),y.numerator,y.denominator,v.down(y-F(v.HAN[w][0]),6)))
p('## 2. Continuous curve on [0, 12]\n')
p('e_std is an infimum of functions affine in U, hence concave, so chords between certified points are lower bounds for every U in between.\n')
hu=v.hull(P);sl=v.check_envelope(P,hu)
p('| interval | L(U) (coefficients rounded down) |');p('|---|---|')
for (a,x),(b,y),z in zip(hu,hu[1:],sl): p('| [%s, %s] | %s + %s (U - %s) |'%(a,b,v.down(x,9),v.down(z,9),a))
p('\n| U | L(U) | U | L(U) | U | L(U) |');p('|---|---|---|---|---|---|')
g=[(F(k,2),v.envelope(hu,F(k,2))) for k in range(25)]+[None]*2
for k in range(9): p('|'+'|'.join(' %s | %s '%(float(z[0]),v.down(z[1],9)) if z else '  |  ' for z in (g[k],g[k+9],g[k+18]))+'|')
p('\n## 3. Double occupancy D = <n_up n_dn>\n')
p('With e(U) <= E: (L(V+) - E)/(V+ - U) <= D <= (E - L(V-))/(U - V-). Two kinds of L(V) are used:\n')
p('- concavity only: the energy bounds of section 1;')
p('- stationarity: separate certificates for hopping + V D in ground states at U, which also use rows <[H_U, X]> = 0. This is a constraint Han\'s bootstrap also imposes. These rows are not used in the table or the curve above.\n')
tops=(('(a) Conditional on e_std(U) <= E_AFQMC + 2 sigma',{F(u):F(z[0])+2*F(z[1]) for u,z in v.AFQMC.items()}),('(b) Unconditional: antiferromagnetic Slater determinant on the infinite lattice as upper bound',{F(u):v.hartree_fock(F(u),*q)[0] for u,q in v.SLATER.items()}))
for lab,tp in tops:
    c=lab[1]=='a';p('### '+lab+'\n');p('| U | E used (rounded up) | concavity only | with stationarity | V+, V- |'+(' Han K=7 | sharper end than Han | AFQMC D |' if c else ''));p('|---|---|---|---|---|'+('---|---|---|' if c else ''))
    for u,t in tp.items():
        r=None
        if any(w>u for w in P): r=v.bracket(P,u,t)
        n=dict(P);n.update({V:max(x,n.get(V,x)) for (w,V),x in S.items() if w==u});q=v.bracket(n,u,t) if any(w>u for w in n) else None
        one=lambda z:'[%s, %s]'%(v.down(z[0],6),v.up(z[2],6))
        r0=one(r) if r else 'D <= '+v.up(min((t-x)/(u-w) for w,x in P.items() if w<u),6)
        row='| %s | %s | %s | %s | %s |'%(u,v.up(t,9),r0,one(q) if q else r0,'%s, %s'%(q[1],q[3]) if q else '-')
        if c:
            h=v.HAN.get(u)
            if h: row+=' [%s, %s] | %s |'%(h[1],h[2],' and '.join([x for x,y in (('lower',q[0]>F(h[1])),('upper',q[2]<F(h[2]))) if y]) or 'neither')
            else: row+=' none | n/a |'
            row+=' %s |'%v.AFQMC[u][2]
        p(row)
    p('')
p('Han uses the DMRG energy itself as E_ub; (a) here uses the AFQMC energy plus two standard errors, which is slightly weaker as an input. Narrow offsets such as 1/4 or 1/2 were not computed: the slope error is (E - L)/offset, about 0.16 at offset 1/4 for U = 4, so wide offsets give tighter brackets.\n')
p('Stationarity certificates:\n');p('| U | V | hopping + V D >= | exact | orbits | Ward rows | stationarity rows | mutations |');p('|---|---|---|---|---|---|---|---|')
for k,(f,sha,B) in v.OCCUPANCY.items():
    b=bl(k);p('| %s | %s | %s | `%d/%d` | %s + %s | %s | %s | %s |'%(*k,v.down(B,12),B.numerator,B.denominator,b[0],b[1],b[2],b[3],b[4]))
p('\n## 4. Verification receipts\n')
for l in fin:
    if l: p('- '+l)
p('- verifier: %s certificates, %s mutations rejected, 0 survived (%s, plus the mutations of the envelope and of the brackets)'%(total[1],total[2],', '.join('%s %s'%('U=%s'%k if not isinstance(k,tuple) else 'U=%s,V=%s'%k,bl(k)[4]) for k in [*v.CLAIMS,*v.OCCUPANCY])))
p('- The mutation list is the same for every certificate, except that the entries which force a rebuild of every block run on U = 8 only, and 5 stationarity entries run where such rows exist.')
p('- `verify_mott_curve.py` uses the standard library, integers and Fractions only, raises `ValueError` subclasses and has no `assert`.')
p('- PSD check: each Gram matrix is given as L L^T with integer lower-triangular L and positive pivots, which is an exact LDL^T factorisation (pivots L_jj^2). Blocks of order at most 40 are additionally re-eliminated from the assembled Gram matrix. Larger blocks were not re-eliminated.\n')
p('| certificate | sha256 |');p('|---|---|')
for f,sha,_ in [*v.CLAIMS.values(),*v.OCCUPANCY.values()]: p('| `%s` | `%s` |'%(f,sha))
p('\n## 5. Small-cluster check of the U/4 shift (`ed_sanity.py`, exact LDL^T bisection)\n')
p('| U | cluster | E_std/N in | E_PH/N in | shift |');p('|---|---|---|---|---|')
for m in re.finditer(r'U =\s+(\d+)\s+(.*?)\s+E_std/N in (\(.*?\))\s+E_PH/N in (\(.*?\))\s+shift (\S+)',ed): p('| %s | %s | %s | %s | %s |'%m.groups())
p('\nOpen clusters tile the plane, so their energies per site are upper bounds and lie above every certified lower bound. The periodic 2x2 cluster doubles its bonds, is smaller than the certificate windows, and only tests the convention.\n')
p('## 6. Scope\n')
p('- N0, exact arithmetic verified in Python (given the analytic steps listed below): the energy bounds of section 1, the curve of section 2 and the brackets (b). They apply to translation-invariant states of the infinite lattice with one electron per site, and to periodic L x L tori at least as large as the window printed for each certificate (energies: %s). The curve and the brackets also use -16/pi^2 at U = 0, which is an infinite-lattice value.'%', '.join('U=%s: %s'%(u,bl(u)[5]) for u in v.CLAIMS))
p('- N1, conditional: the brackets (a) assume the published AFQMC energies plus two standard errors are upper bounds.')
p('- N1, analytic steps used but not machine-checked: concavity in U; -16/pi^2 as the free energy; the Slater-determinant formula; that energy-minimising translation-invariant states are stationary (particle-hole averaging, then Bratteli, Kishimoto and Robinson 1978; cited from memory, not looked up).')
p('- N2, target missed: U = 6 reached %s, short of -0.692. The largest basis tried for U = 6 did not finish in the time budget. A U = 6 run with stationarity rows gave -0.692358 (exact arithmetic of the search code, not in the verifier), also short.'%v.down(P[F(6)],6))
p('- N2, not done: no Lean proof of any bound in this run. The U = 8 certificate used here (150 + 39 orbits) also has no Lean proof; the earlier Lean proof covers the weaker 130 + 37 orbit certificate.')
p('- The operator bases came from floating-point searches. Nothing here shows that they are optimal.')
open(W+'/OPUS21_MOTT_CURVE_REPORT.md','w').write('\n'.join(o)+'\n')
