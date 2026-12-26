#!/usr/bin/env python3
"""Deterministic illustrative rounding experiment; no claim of hardware equivalence."""
import json, math, random, struct, sys
from fractions import Fraction
from pathlib import Path
H=Path(__file__).resolve().parent
ROOT=H.parent/'w15b_portals'/'matmul-explicit-schemes'
source=Path(sys.argv[1]) if len(sys.argv)>1 else H/'sample60_normal.json'
data=json.loads(source.read_text())
rows=[r for r in data['schemes'] if r['rationality']!='non_dyadic' and Fraction(r['max_abs_coeff'])<=4]
rows=sorted(rows,key=lambda r:(Fraction(r['G_per_mnp']),r['file']))[:5]

def bf(x):
    try: bits=struct.unpack('>I',struct.pack('>f',x))[0]
    except OverflowError: return math.copysign(float('inf'),x)
    if bits&0x7f800000==0x7f800000: return x
    bits=(bits+0x7fff+((bits>>16)&1))&0xffff0000
    return struct.unpack('>f',struct.pack('>I',bits))[0]

def run(row,mode):
    d=json.loads((ROOT/row['file']).read_text()); m,n,p=d['n']; R=d['m']
    rng=random.Random(20261220)
    inputs_a=[rng.uniform(-.75,.75) for _ in range(m*n)]
    inputs_b=[rng.uniform(-.75,.75) for _ in range(n*p)]
    saturations=0
    if mode=='BF16': q=bf
    else:
        bits=int(mode[3:]); scale=2**(bits-2); low=-(2**(bits-1)); high=2**(bits-1)-1
        def q(x):
            nonlocal saturations
            a=round(x*scale)
            if a<low or a>high: saturations+=1
            return max(low,min(high,a))/scale
    a=list(map(q,inputs_a)); b=list(map(q,inputs_b))
    truth=[sum(a[i*n+j]*b[j*p+k] for j in range(n)) for k in range(p) for i in range(m)]
    school=[]
    for k in range(p):
        for i in range(m):
            s=0.0
            for j in range(n): s=q(s+q(a[i*n+j]*b[j*p+k]))
            school.append(s)
    school_sat=saturations; saturations=0
    out=[0.0]*(m*p)
    for r in range(R):
        forms=[]
        for name,arr in [('u_sparse',a),('v_sparse',b)]:
            term=d[name][str(r)]; s=0.0
            for i,c in zip(term['i'],term['c']): s=q(s+q(float(Fraction(c))*arr[i]))
            forms.append(s)
        prod=q(forms[0]*forms[1]); term=d['w_sparse'][str(r)]
        for z,c in zip(term['i'],term['c']): out[z]=q(out[z]+q(float(Fraction(c))*prod))
    def err(o):
        return {'relative_l2':math.sqrt(sum((x-y)**2 for x,y in zip(o,truth))/sum(y*y for y in truth)),'max_abs':max(abs(x-y) for x,y in zip(o,truth))}
    return {'scheme':row['file'],'mode':mode,'schoolbook':err(school),'scheme_error':err(out),'schoolbook_saturations':school_sat,'scheme_saturations':saturations}
results=[run(row,mode) for row in rows for mode in ('BF16','INT8','INT4')]
output={'scope_complete':data['complete'],'selection':'five lowest normalized G among dyadic/integer, max coefficient <=4, from input results','seed':20261220,'trials_per_shape':1,'rounding':'BF16 rounds each scalar op via float32 then bfloat16; integers are signed saturating fixed point, scale 2^(bits-2), nearest-even rounding every op; input uniform [-0.75,0.75]; exact baseline uses quantized inputs','results':results}
(H/'precision_simulation.json').write_text(json.dumps(output,sort_keys=True,indent=2,allow_nan=False)+'\n')
print(json.dumps(results,sort_keys=True,indent=2))
