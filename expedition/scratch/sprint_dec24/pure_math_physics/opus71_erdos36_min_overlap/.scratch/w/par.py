from bb3 import *
import multiprocessing as mp
def work(a):
    Om,S,K,grid,stack,T,nm,seed=a
    P,lo,hi=make(Om,S,K,*grid);P.alt,_,_=make(Om,S,K,grid[0]+17,grid[1]+64);P.lowthr=2e-6
    r=run(P,stack,T,hi-lo,name=nm,its=(200,500,1500),verbose=60,seed=seed,capw=6e-4)
    r["nm"]=nm;return r
if __name__=="__main__":
    Om=float(sys.argv[1]);S=[int(z) for z in sys.argv[2].split(",")];K=int(sys.argv[3]);T1=float(sys.argv[4]);T2=float(sys.argv[5]);J=int(sys.argv[6]);tag=sys.argv[7];grid=(80,400)
    P,lo,hi=make(Om,S,K,*grid);t0=time.time()
    r0=work((Om,S,K,grid,[(lo,hi,0)],T1,"root",None));leaves=[(a,b,0,j) for a,b,j in r0["leaves"]];pools=[r0["certs"]]
    stack=r0["stack"]+[(a,b,0) for a,b,_ in r0["fail"]];print("frontier",len(stack),"vol",r0["vol"],flush=True)
    rnds=0
    with mp.Pool(J) as pool:
        while stack and time.time()-t0<T1+T2:
            rnds+=1;stack.sort(key=lambda z:-np.prod((z[1]-z[0])/(hi-lo)));good=[c for c in pools[0]]
            nchunk=min(len(stack),J*3);tt=min(150,T1+T2-(time.time()-t0)+5)
            jobs=[(Om,S,K,grid,stack[i::nchunk][::-1],tt/3,"r%dj%d"%(rnds,i),good[-3000:]) for i in range(nchunk)]
            base=len(good[-3000:]);off=len(good)-base;stack=[]
            for r in pool.imap_unordered(work,jobs):
                new=r["certs"][base:];o2=len(pools[0]);pools[0]=pools[0]+new
                for a,b,j in r["leaves"]:leaves.append((a,b,0,off+j if j<base else o2+j-base))
                stack+=r["stack"]+[(a,b,0) for a,b,_ in r["fail"]]
            vol=sum(np.prod((b-a)/(hi-lo)) for a,b,_,_ in leaves)
            print("ROUND",rnds,"certs",len(pools[0]),"leaves",len(leaves),"stack",len(stack),"vol %.9f"%vol,round(time.time()-t0),flush=True)
            pickle.dump(dict(Om=Om,S=S,fr=P.fr,root=(lo,hi),certs=pools[0],leaves=[(a,b,j) for a,b,_,j in leaves],stack=stack),open("par_%s.pkl"%tag,"wb"))
    print("FINISHED" if not stack else "TIMEOUT",tag,flush=True)
