import importlib.util,json,math,sys
from multiprocessing import Pool
sys.path.insert(0,'trial')
import verify_kerr_newman_kappa_spin as v
def main():
    L={}
    for f in ('res2.txt','res3.txt','res4.txt'):
        for l in open(f):
            r=json.loads(l); L.setdefault((r['a'],r['Q'],'%.6g'%r['Ec']),[]).append((r['m'],r['lnA'],r['ham'],r['n']))
    orig=v.pool
    def pool(f,jobs,workers=4):
        if f is not v.bounce: return orig(f,jobs,4)
        out=[None]*len(jobs); miss=[]
        for i,j in enumerate(jobs):
            c=sorted(L.get((j[0],j[1],'%.6g'%j[2]),[])); 
            if not c: miss.append(i); continue
            out[i]=min(c,key=lambda t:abs(t[0]-j[3]))[1:]
        for i,o in zip(miss,orig(v.bounce,[jobs[i] for i in miss],4)): out[i]=o
        print("lookup",len(jobs)-len(miss),"live",len(miss)); return out
    v.pool=pool; d=v.compute(4); open('trial/predictions.json','w').write(json.dumps(d,indent=1)+"\n")
if __name__=="__main__": main()
