"""Independent exact comparison of the two 2026 Angles Munne-Huber duals.
Data only: github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates,
cerf/general/{8_9_3,10_5_4}.jl. Pairs represent constant and sqrt(3) parts in
row-major order, in increasing (a,k). No external code is loaded.
"""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import runpy
from math import isqrt

root=Path(__file__).resolve().parent
audit=runpy.run_path(str(root/'independent_audit_qec_hd.py'))
require=audit['require']

def test(n,K,d,approx,data):
    param=(2,n,K,d)
    forms=audit['forms'](n,K)
    rows=audit['rows3'](param)
    total=Counter()
    entries=iter(data['Y'])
    def use(vector,s):
        for j,b in vector.items():
            total[j]+=b*s
    def lin(pair,exponent=0):
        u,v=map(F,pair)
        if exponent%2:
            u,v=3*v,u
        return 3**(exponent//2)*(u+v*approx)
    rank=0
    for a,k in sorted(audit['gst'](n)):
        block=forms['G1',a,k]
        mat=[]
        for i,row in enumerate(block):
            line=[]
            for j,vec in enumerate(row):
                # First conjugate the algebraic dual by diag(sqrt(3)^i),
                # reducing z^2=3. Only then evaluate linear forms at approx.
                y=lin(next(entries),i+j+2*k)
                line.append(y)
                use(vec,y)
            mat.append(line)
        rank+=audit['psd'](mat)
    require(next(entries,None) is None and len(data['C'])==d, 'data length')
    for j,coef in enumerate(data['C']):
        use(rows['KL'+str(j)][1],-lin(coef)/2**n)
    for i in range(1,n+1):
        row=rows['RS'+str(i)][1]
        key=audit['single'](i)
        use(row,-total[key]/row[key])
    result=audit['cleaned'](total)
    require(result=={audit['ZERO']:-1},'residual',len(result),list(result.items())[:2])
    print(param,'r',approx,'dual rank',rank,'objective -1, residual exactly 0')

if __name__=='__main__':
    for n,K,d in [(8,9,3),(10,5,4)]:
        data=audit['read'](root/'literature'/f'{n}_{K}_{d}.json')
        denom=10**30
        a=isqrt(3*denom**2)
        require(a*a<3*denom**2<(a+1)**2,'bracket')
        for numerator in (a,a+1):
            test(n,K,d,F(numerator,denom),data)
