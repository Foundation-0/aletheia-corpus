import json,numpy as np
X=np.arange(256)[:,None]>>np.arange(8)&1
T=np.array(json.load(open('ref.json'))['T_core'])
M=(X@T.reshape(8,-1)).reshape(-1,8,8)%2
exec(open('distribution.py').read().split('def ranks')[1].split('G=decomp')[0].join(['def ranks','']))
exec(open('survivors.py').read().split('cases=json')[1].split('for k,line')[0].join(['cases=json','']))
R=np.loadtxt('cases.dat',dtype=int)
directions=[]
for k,(x,g) in enumerate(cases):
 A,S=get(x,g)
 if not np.array_equal(A.ravel(),R[k]):raise ValueError
 directions.append([int(np.where(X[:,(x&-x).bit_length()-1]==0)[0][S[1<<j]]) for j in range(7)])
json.dump(directions,open("deliverable/data/flags.json","w"))
