import sys,json
sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from fractions import Fraction as F
import check_fusion_certificate as C
K=[F('257.213'),F('115.675'),F('39.538')]
cs={'nominal':(F(8),F(3,20),F(0)),'adverse':(F('8.8'),F('.18'),F(3,400)),'favorable':(F('7.2'),F('.12'),F(-3,400))}
for n,(g,t,d) in cs.items():
    l=[l for l in open('o_%s.txt'%n[:3]) if ' 0.5 0.3 0 ' in l][0];P,H=json.loads(l.split('None ')[-1])
    P=[[F(round(v*100),100) for v in r] for r in P];done=False
    for k in range(0,40):
        h=[F(round(v*(1-k/10000)*100),100) for v in H]
        try:C.check_invariant(P,K,h,[(g,t,F(1))],F(1,2),F(3,10),d,F(3,2),F(3,10));done=True;break
        except C.MathReject as e:pass
    q=lambda v:'Q("%s")'%v
    print('    "%s": {"shape": [[%s],\n                          [%s],\n                          [%s]],\n                "helper": [%s], "decay": Q("1/2"), "drift": Q("3/10")},'%(n,*[', '.join(map(q,r)) for r in P],', '.join(map(q,h))),'' if done else 'FAIL')
