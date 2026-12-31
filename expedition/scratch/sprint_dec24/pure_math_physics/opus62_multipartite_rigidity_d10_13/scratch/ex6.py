import sys
from multiprocessing import Pool
from ex5 import *
from ex2 import Pok,split_best,Osub,hered,surplus
def defic(d,t):
    N=sum(t);m=N-d-1;best=sum(comb(n,2) for n in t)-D(m)
    for i in range(len(t)):
        best=max(best,sum(max(0,D(t[i]+t[j]-m)-t[j]) for j in range(len(t)) if j!=i)-t[i])
    if len(t)>=3: best=max(best,Osub(d,t,3))
    return max(0,best)
def job2(a): return a,fast_def(a[0],a[1],0),defic(*a)
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    J=[(d,t) for d in range(lo,hi+1) for t in viol(d) if Pok(d,t)]
    with Pool(int(sys.argv[3])) as p: R=p.map(job2,J,chunksize=4)
    print("exceptions",len(R),"mismatch",[r for r in R if r[1]!=r[2]][:10])
    for d in range(lo,hi+1):
        E=[t for a,t in J if a==d]
        ns=[t for t in E if Osub(d,t,2)<=0 and Osub(d,t,3)<=0 and split_best(d,t)<=surplus(d,t)]
        nh=[t for t in ns if hered(d,t)<=0]
        s=[t for t in E if split_best(d,t)<=surplus(d,t)]
        kk={}
        for t in E: kk[len(t)]=kk.get(len(t),0)+1
        print(d,len(E),dict(sorted(kk.items())),"pass Split(whole)",len(s),s[:3],"pass O+Split",ns[:4],"O+hered",nh)
