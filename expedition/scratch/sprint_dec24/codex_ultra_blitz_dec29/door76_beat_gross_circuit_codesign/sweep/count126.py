"""Count all minimum-weight pure logical supports for the two cyclic length-126 matrices."""
import csv
import sys
from collections import Counter

def tally(a,b):
    g=63
    checks=[[(i-j)%g for j in b]+[g+(i-j)%g for j in a] for i in range(g)]
    parity=[sum(1<<i for i,row in enumerate(checks) if q in row) for q in range(2*g)]
    stab={}
    def reduceword(v):
        while v:
            r=v.bit_length()-1
            if r not in stab:
                break
            v^=stab[r]
        return v
    for i in range(g):
        s=sum(1<<((i+j)%g) for j in a)+sum(1<<(g+(i+j)%g) for j in b)
        t=reduceword(s)
        if t:
            stab[t.bit_length()-1]=t
    if len(stab)!=57:
        raise ValueError("rank")
    found=set()
    def walk(v,syndrome,banned,left):
        if not syndrome:
            if reduceword(v):
                if left:
                    raise ValueError("shorter logical")
                found.add(v)
            return
        if syndrome.bit_count()>3*left:
            return
        for q in checks[(syndrome & -syndrome).bit_length()-1]:
            bit=1<<q
            if bit&banned:
                continue
            banned|=bit
            walk(v|bit,syndrome^parity[q],banned,left-1)
    walk(1,parity[0],1,9)
    walk(1<<g,parity[g],(1<<(g+1))-1,9)
    expanded=set()
    mask=(1<<g)-1
    for v in found:
        for i in range(g):
            expanded.add(v)
            v=((v<<1)&((mask-1)*(1+(1<<g))))|((v>>(g-1))&(1+(1<<g)))
    if not expanded:
        raise ValueError("no minimum supports")
    return Counter((v&mask).bit_count() for v in expanded)

def run():
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["a","b","total"]+[f"left_{j}" for j in range(11)])
    for b in [(0,11,25),(0,13,35)]:
        counts=tally((0,1,6),b)
        out.writerow(["0 1 6"," ".join(map(str,b)),sum(counts.values())]+[counts[j] for j in range(11)])

if __name__=="__main__":
    run()
