import sys;sys.path.insert(0,'search')
from fo import *
E=nbh(tri);print(tri,E)
for k,r in((1,0),(4,0),(4,8),(4,24)):
    p=Prob(tri,E,k,r);print('9-site kmax',k,'rank',r,'words',p.nw,'classes',len(p.grp));p.run([3e-2,1e-2,3e-3,1e-3,3e-4],300)
