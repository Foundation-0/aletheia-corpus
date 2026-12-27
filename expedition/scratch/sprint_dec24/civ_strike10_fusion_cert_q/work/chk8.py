import json,itertools
from opt4 import *
from opt5 import check_enter
t=open('e1c.txt').read().split('\n');P1=np.round(np.array(json.loads(t[1])),1);H1=np.round(np.array(json.loads(t[0][t[0].index('['):]))*.9998,3)
ln=[l for l in open('k_1_.01_.8992.txt') if ' -0.2 t' in l][0];P2,H2=json.loads(ln[ln.index('[[['):]);P2=np.round(np.array(P2),1);H2=np.round(np.array(H2)*.9998,3)
Kr=np.round(K,2)
print(P2.tolist(),H2.tolist(),Kr)
print('E1',[[round(lm(P1,G,g,t,.5,.2),4) for g,t in box] for G in(Kr,H1)],'H',(H1@np.linalg.solve(P1,H1))**.5/UM)
print('E2 H',[round(lm(P2,H2,g,t,1,.01),4) for g,t in box],(H2@np.linalg.solve(P2,H2))**.5/UM,'zext',np.linalg.inv(P2)[0,0]**.5)
for k in(.2,.3,.4,.5,.8,1.2):
    G=np.round(k*P2[:,2]);print(k,G,[round(lm(P2,G,g,t,1,.01),4) for g,t in box],check_enter(P2,G,.0525))
print('contain',eigh(P1,P2,eigvals_only=True)[-1]*.01)
Sr=np.round(S,2);Sr[2]=Sr[:,2]=Kr
Q=np.outer(Kr,Kr)-A0.T@Sr-Sr@A0;print(Sr.tolist(),Q)
