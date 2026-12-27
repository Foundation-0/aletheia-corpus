# pick rational seeds verified by exact checker primitives
import sys,json,re
sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from fractions import Fraction as F
import check_fusion_certificate as C
from opt4 import *
def fr(m,d): return [[F(round(v*10**d),10**d) for v in r] for r in m]
plants=[(F(36,5)if i==0 else F(44,5),F(3,25) if j==0 else F(9,50),F(1)) for i in(0,1) for j in(0,1)]
Kq=[F('257.213'),F('115.675'),F('39.538')]
def refine(P,H0,gain,al,be,dig):
    # best helper for fixed P: maximize worst margin numerically
    from scipy.optimize import minimize
    Pf=np.array([[float(v) for v in r] for r in P]);Pi=np.linalg.inv(Pf)
    f=lambda H:max(lm(Pf,H,float(p[0]),float(p[1]),float(al),float(be)) for p in plants)
    g=lambda H:1-2e-4-(H@Pi@H)/UM**2
    from scipy.optimize import differential_evolution
    best=None
    # parametrize: small moves in H on boundary
    r=minimize(lambda v:v[3],np.append(H0,f(np.array(H0))),constraints=[{'type':'ineq','fun':lambda v:g(v[:3])}]+[{'type':'ineq','fun':(lambda v,p=p:v[3]-lm(Pf,v[:3],float(p[0]),float(p[1]),float(al),float(be)))} for p in plants],method='SLSQP',options=dict(maxiter=200))
    H=r.x[:3];print('margin',r.x[3],g(H));return [F(round(v*10**dig),10**dig) for v in H]
def test(P,gain,H,al,be):
    try:C.check_invariant(P,gain,H,plants,F(al),F(be),F(3,400),F(3,2),F(3,10));return 'OK'
    except C.MathReject as e:return str(e)
t=open('e1c.txt').read().split('\n');P1=fr(json.loads(t[1]),2);H1=json.loads(t[0][t[0].index('['):])
H1=refine(P1,H1,Kq,F(1,2),F(1,5),2);print('E1',test(P1,Kq,H1,F(1,2),F(1,5)),[str(h) for h in H1])
ln=[l for l in open('k_1_.01_.8992.txt') if ' -0.2 t' in l][0];P2,H2=json.loads(ln[ln.index('[[['):]);P2=fr(P2,1)
K2=[F(482),F(249),F(179)];H2=refine(P2,H2,K2,F(1),F(1,100),2);print('E2',test(P2,K2,H2,F(1),F(1,100)),[str(h) for h in H2])
def s(P): return '[['+'], ['.join(', '.join('Q("%s")'%v for v in r) for r in P)+']]'
p='../deliverable/fusion_cert_engine.py';x=open(p).read()
v=lambda H:'['+', '.join('Q("%s")'%h for h in H)+']'
x=x.replace('SEED_P1',s(P1).replace('], [','],\n                   [')).replace('SEED_P2',s(P2).replace('], [','],\n                   [')).replace('SEED_H1',v(H1)).replace('SEED_H2',v(H2))
open(p,'w').write(x)
for lv in (F(105,10000),F(106,10000),F(107,10000),F(1077,100000)):
    print(lv,C.positive_definite([[P2[i][j]-lv*P1[i][j] for j in range(3)] for i in range(3)]))
