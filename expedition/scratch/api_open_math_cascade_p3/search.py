import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from wells import seek,F
from random import Random
def explore():
    rng=Random(3411901)
    for j in range(120000):
        a,b,c,d,e,f,g=[rng.randrange(x,y) for x,y in [(88,175),(25,68),(22,64),(1,40),(49,120),(23,85),(1,40)]]
        if (c+d)*(a-b) <= d*(a+e) or a<=e and d>3:continue
        # Upper y=0 at tips, y=d near centre. Lower y=-c,-c-g.
        T=[(-a,0),(-b,d),(b,d),(a,0),(e,-c),(0,-c-g),(-e,-c)]
        if any((v-x)*(l-y)>=(w-y)*(k-x) for (x,y),(v,w) in zip(T,T[1:]+T[:1]) for k,l in T if (k,l) not in [(x,y),(v,w)]):continue
        P=[(F(x,100),F(y,100),1) for x,y in T]
        seeds=[(F(x,100),F(y,100)) for x,y in [(b,(d-2*c-g)//3),(e,(2*d-c)//3),(a*2//3,(d-c)//3),(b//2,(2*d-c)//3),((a+b)//2,-c//2)]]
        roots=seek(P,1,seeds)
        good=[(x,y) for x,y in roots if x>10**8]
        if len(good)>=2:
            print(j,T,good,flush=True)
            return
if __name__=='__main__':explore()
