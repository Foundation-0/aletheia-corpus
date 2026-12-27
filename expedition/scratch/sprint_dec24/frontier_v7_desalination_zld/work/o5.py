import jobs
from jobs import *
import sys
OLD=[json.loads(l) for l in open('db_old.jsonl')]
S4={'S_um':400.}; FL={'S_um':400.,'A_lmh_bar':1.05,'B_lmh':0.15,'km':1.54e-5}
def ob(nm,S,cap=14.):
    c=[d for d in OLD if d['nm']==nm and d['cap']==cap and d['ph']=={'S_um':float(S)}]
    return [min(c,key=lambda d:d['f'])['x']] if c else []
H=ob('hyb',400); HM=[[1.0]+H[0]]
A=[('hybm',c,S4,HM+ob('hybm',500),2,300,2) for c in (6.,8.,10.,20.)]+[(n,14.,S4,ob(n,400) if n!='hybm' else HM,2,300,1) for n in ('hyb','hyb','hybm','nobleed','notaper','nooffset','noiso','crofront','hyb4','hyb2')]
A[5]=('hyb',14.,S4,[HM[0][1:]]+ob('noiso',400),2,300,7)
B=[('hybm',14.,{'S_um':float(S)},ob('hybm',v),2,300,3) for S,v in ((100,100),(200,200),(300,300),(450,500),(500,500),(600,600),(700,700),(800,700),(1000,1000),(1200,1000))]
B+=[('hyb',14.,{'S_um':float(S)},H,2,300,3) for S in (600,800,1000)]+[('hybm',14.,FL,HM+ob('hybm',500),2,300,4)]
C=[('cas3',c,S4,[],2,250,2) for c in (11.4,12.,14.,20.)]+[('cas3',14.,{'S_um':float(S)},[],2,250,5) for S in (100,200,300,500,520,540,560,580,600,700,800)]
C+=[('cas2',14.,S4,[],2,250,1),('cas4',14.,S4,ob('cas4',400),2,300,1),('cas3',14.,FL,[],2,250,5),('bat',14.,FL,[],2,120,1),('ro',14.,FL,[],2,120,1),('bat',14.,S4,[],2,120,1),('ro',14.,S4,[],2,120,1)]
if __name__=='__main__':
    go({'A':A,'B':B,'C':C}[sys.argv[1]],int(sys.argv[2]),110)
