from bb import *
class PT(Prob):
    """adds subadditivity cuts 1/2(M_{i+j}+M_{i+j+1}) <= M_i+M_j for cells within xmax of 0, both signs"""
    def __init__(s,*a,xmax=.3,**k):
        s.xmax=xmax;super().__init__(*a,**k)
    def build(s):
        super().build();nM=s.nM;h=4/nM;mid=nM//2;n=int(round(s.xmax/h));R=[];C=[];V=[];r=0;s.tri=[]
        cut=int(round(1.0/h))
        for sg in(0,1):
            idx=(lambda i:mid+i) if sg==0 else (lambda i:mid-1-i)
            for i in range(n):
                for j in range(i,n):
                    if i+j+1>=cut:continue
                    for c,v in((i+j,.5),(i+j+1,.5),(i,-1.),(j,-1.)):R.append(r);C.append(s.nf+idx(c));V.append(v)
                    r+=1;s.tri.append((sg,i,j))
        s.Abox=sp.vstack([s.Abox,sp.csc_matrix((V,(R,C)),shape=(r,s.nv))]).tocsc();s.bbox=np.r_[s.bbox,np.zeros(r)]
if __name__=="__main__":
    K,nf,nM=map(int,sys.argv[1:4]);fr=list(range(1,K+1))
    for xm in map(float,sys.argv[4].split(",")):
        P=Prob(fr,[2],nf,nM,.3806) if xm==0 else PT(fr,[2],nf,nM,.3806,xmax=xm)
        for a in(.38,.387,.39,.395):
            c=np.array([0,a,0.]);t=time.time();R=P.solve(c-1e-4,c+1e-4)
            print(K,nf,nM,xm,a,R[1:] if R else None,round(time.time()-t,2),flush=True)
        M=P.lastx[P.nf:-1];print(np.round(M[nM//2:nM//2+20],3))
