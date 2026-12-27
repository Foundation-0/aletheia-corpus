import sys
sys.path.insert(0,'.')
import fusion_cert_engine as E, check_fusion_certificate as C
from fractions import Fraction as Q
for name,(g,w,p,left,right) in E.CASES.items():
    f=E.Flow(g,w,p,E.BASE_GAIN)
    limit,row=E.ceiling(g,w,Q(1),p)
    edges=(-E.ceiling(g,w,Q(1),-p)[0],limit)
    end=E.TERMINAL[name]
    try:C.check_invariant(end["shape"],E.BASE_GAIN,end["helper"],[(g,w,Q(1))],end["decay"],end["drift"],p,E.LIMIT,E.GAP)
    except Exception as exc:print('invalid',exc)
    print(name,'limit',limit)
    for j in range(-4,5):
        start=left+Q(j,10000)
        ss=E.settle(f,start,start,end["shape"])
        es=E.escape(f,start,start,row,edges) if not ss else None
        print(start, 'safe' if ss else 'escape' if es else '?',len((ss or es or '').split()))
