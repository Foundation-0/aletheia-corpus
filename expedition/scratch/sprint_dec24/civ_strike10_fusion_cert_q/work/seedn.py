import sys,json
sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from fractions import Fraction as F
import check_fusion_certificate as C
K=[F('257.213'),F('115.675'),F('39.538')]
for l in open('o_nom.txt'):
    P0,H=json.loads(l.split('None ')[-1])
    for dig in (1,2,3):
        P=[[F(round(v*10**dig),10**dig) for v in r] for r in P0];why={}
        for k in range(0,60):
            h=[F(round(v*(1-k/5000)*1000),1000) for v in H]
            try:C.check_invariant(P,K,h,[(F(8),F(3,20),F(1))],F(1,2),F(3,10),F(0),F(3,2),F(3,10));print('OK',l[:12],dig,k,json.dumps([[str(v) for v in r] for r in P]),[str(x) for x in h]);break
            except C.MathReject as e:why[str(e)]=why.get(str(e),0)+1
        else:print(l[:12],dig,why)
