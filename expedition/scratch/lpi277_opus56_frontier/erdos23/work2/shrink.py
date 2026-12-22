from sharp import *
import concurrent.futures as cf, os, random
os.environ['OMP_NUM_THREADS']='1'
def feas(cl,types,bs):
    try: S,RM,drop,con,sid,st,lp,Xs=run(cl,types,'one' in bs,'1e-5',bs,False)
    except Exception as e: return None
    if len(lp)<len(cl): return None
    if st[1]<1e-7 and min(lp)>3e-7 and all(x==x for x in lp): return min(lp[len(S[7]):]),lp
    return None
if __name__=='__main__':
    cl=parse('cuts49.txt');types=list(TL.values());bs=types+['one']
    print(feas(cl,types,bs)is not None)
    ex=cf.ProcessPoolExecutor(8)
    ch=True
    # first shrink blocks
    while ch:
        ch=False
        c=[[b for b in bs if b!=x] for x in bs];r=list(ex.map(feas,[cl]*len(c),[types]*len(c),c))
        ok=[(x[0],i) for i,x in enumerate(r) if x]
        if ok: i=max(ok)[1];print('drop block',bs[i],r[i][0]);bs=c[i];ch=True
    ch=True
    while ch:
        ch=False
        c=[[b for b in cl if b!=x] for x in cl];r=list(ex.map(feas,c,[types]*len(c),[bs]*len(c)))
        ok=[(x[0],i) for i,x in enumerate(r) if x]
        if ok: i=max(ok)[1];print('drop cut',cl[i],r[i][0]);cl=c[i];ch=True
    print(bs);print(cl)
