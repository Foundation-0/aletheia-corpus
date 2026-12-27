import sys; sys.path.insert(0,'deliverable')
import verify_carbon_certs as V, multiprocessing
from fractions import Fraction as F
c=V.parse(V.load('deliverable/certs')['cert3_climate_box'])
def g(r):
    m=V.cell(c['physics'],c['zones'],c['scenario'],*r['cell'])
    return {k:float((r[k]-v)*(1 if u else -1)) for k,(v,u) in m.items()}
if __name__=='__main__':
    with multiprocessing.get_context('fork').Pool(12) as P: L=P.map(g,c['claims']['cells'][::3])
    for k in L[0]: print(k,'min slack %.6f max %.6f'%(min(x[k] for x in L),max(x[k] for x in L)))
