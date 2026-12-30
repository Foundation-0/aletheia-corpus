from weyl import *
from scipy.optimize import linprog
def geometry(d):
    A=cartan(d)
    D=9-d
    K=np.rint(np.linalg.inv(A)*D).astype(int)
    from itertools import combinations
    cand=[]
    # nearest point constrained by all fundamental weights
    for J in combinations(range(2*d),d):
        try: x=np.linalg.solve(np.vstack((K,np.eye(d)))[list(J)],np.r_[np.diag(K)/2., np.zeros(d)][list(J)])
        except np.linalg.LinAlgError: continue
        if min(x)>-1e-8 and max(K@x-np.diag(K)/2)<1e-8:cand.append(x@K@x/D)
    return A,D,K,max(cand)
def solve(d,h,dirs,step,ver=False):
    A,D,K,R=geometry(d)
    G=grid(K,int(D*(1/np.sqrt(d)/h+R**.5)**2))
    gg=np.sum((G@K)*G,axis=1)*h**2/D
    cols=[]
    ids=[]
    for i in dirs:
        e=np.eye(d,dtype=np.int64)[i] if isinstance(i,int) else np.array(i)
        U=orbit(A,e)
        L=np.sqrt(e@K@e/D)
        print(i,len(U),end=' ',flush=True)
        thresholds=np.arange(0,int(.075*D*L/h)+2,step)
        T=U@K
        blocks=[]
        for start in range(0,len(G),500):
            # integer histogram
            z=abs(G[start:start+500]@T.T).astype(np.int32)
            hist=np.array([np.bincount(u,minlength=int(thresholds[-1]+1))[:int(thresholds[-1]+1)] for u in z],dtype=np.int32)
            a=np.cumsum(hist,axis=1)
            p=np.column_stack([np.sum(z,axis=1),a[:,:-1]]).cumsum(axis=1)
            blocks.append((2*p[:,thresholds]/len(U)-thresholds)*h/(D*L))
        mat=np.concatenate(blocks)
        for k,l in enumerate(thresholds):
            ids.append([i,l,l*h/(D*L),len(U)])
            cols.append(mat[:,k])
    M=np.array(cols).T
    c=np.array([x[2] for x in ids])
    print('grid',len(G),'R2',R)
    # variables t_j = weights / numerator. sum w = a
    b=gg-R*h*h
    r=linprog(np.r_[np.zeros(len(c)),1],A_ub=np.c_[M-b[:,None],-np.ones(len(G))],b_ub=np.zeros(len(G)),A_eq=[np.r_[1/d-c,0]],b_eq=[1.0],method='highs',options={'threads':1})
    w=r.x[:-1]/r.x[:-1].sum()
    W=w@c
    B=max(M@w-gg)+R*h*h
    print('result',d,h,(1/d-W)/B,'noslack',(1/d-W)/(B-R*h*h),'cost',W,'B',B,'active')
    for wi,t in zip(w,ids):
        if wi>1.e-8:print(t,wi)
    return ids,w
if __name__=='__main__':
 for d,dirs in [(6,[0,1,2,5]),(7,[0,4,5,6]),(8,[0,6])]:
    for h in [.03,.022,.018]:
        solve(d,h,dirs,1)
