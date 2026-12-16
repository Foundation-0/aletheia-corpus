import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from wells import seek,F
from random import Random
def explore(alpha):
    rng=Random(28876)
    for j in range(90000):
        a,b,c,d,e,f=[rng.randrange(x,y) for x,y in [(60,170),(10,70),(35,90),(1,40),(35,110),(-28,28)]]
        T=[(-a,0),(-b,d),(e,f),(a,-c),(b,-c-d),(-e,-c-f)]
        if any((v-x)*(l-y)>=(w-y)*(k-x) for (x,y),(v,w) in zip(T,T[1:]+T[:1]) for k,l in T if (k,l) not in [(x,y),(v,w)]):continue
        P=[(F(x,100),F(y,100),1) for x,y in T]
        seeds=[(F(x,100),F(y,100)) for x,y in [(b,(d-2*c-f)//3),(e//2,(d+f-c)//3),((a+b+e)//3,(f-2*c-d)//3),(b//2,-c//2),((a+b)//2,-c//2)]]
        good=[(x,y) for x,y in seek(P,alpha,seeds) if x>10**8]
        if len(good)>=2:
            print(j,alpha,T,good,flush=True)
            return
if __name__=='__main__':
    for a in (2,1):explore(a)
