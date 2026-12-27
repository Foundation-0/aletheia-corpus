import json,re
from opt4 import *
from opt5 import check_enter
ln=[l for l in open('h_1_.01.txt') if ' -0.2 t' in l][0];P2,H2=json.loads(ln[ln.index('[[['):]);P2=np.round(np.array(P2),0);H2=np.round(np.array(H2),2)
P1=np.array([[5832.6,2630.6,766.2],[2630.6,1381.,337.2],[766.2,337.2,177.8]]);H1=np.array([95.88,52.36,16.53])
print('P2',P2.tolist(),'H2',H2,'K2dir',P2[:,2]/P2[0,2],'v',vproj(8,.15,1),vproj(8.8,.18,1))
Kr=np.round(K,2)
for nm,P,Gs,al,be in(('E1',P1,(Kr,H1),.5,.2),('E2',P2,[k*P2[:,2] for k in(.03,.05,.08,.12,.2,.4)]+[H2],1.,.01)):
    print(nm,'zext',np.linalg.inv(P)[0,0]**.5,'zax',P[0,0]**-.5)
    for G in Gs: print(' G',np.round(G,2),'lmax',[round(lm(P,G,g,t,al,be),4) for g,t in box],'ext/um',(G@np.linalg.solve(P,G))**.5/UM, check_enter(P,G,.0525) if nm=='E2' else check_enter(P,G,.0131))
print('contain',eigh(P1,P2,eigvals_only=True)[-1]*.01)
print('S',np.round(S,3).tolist(),'K',K)
