from fractions import Fraction as Q
from itertools import combinations
from subprocess import check_output
from sys import executable

def ok(x):
    if not x:
        raise ArithmeticError('failed inequality or DIMACS mismatch')

# Positive square-root comparisons use a uniformly strict lower approximation.
D=10**11
def root(x):
    l=0
    h=2*D
    while h-l>1:
        i=(h+l)//2
        if i*i*x.denominator<=x.numerator*D*D:
            l=i
        else:
            h=i
    return Q(l,D)
r=Q(51627,100000)
slack=[r*r+root(Q(2,3)*(1-2*r*r)*(1-3*r*r))-Q(1,2)]
t=Q(1,7)
m=t-(1-4*t)/20
a,b,c=t+Q(22,1000),t-Q(198,10000),t-Q(88,10000)
triples=[(a,c,Q(2929,10000)),(a,b,(1-r)*Q(5858,10000)),(b,c,Q(255,1000)),
         (b,2*t-b,Q(28,100)),(b,2*t+Q(99,10000)-b,Q(2929,10000))]
for u,v in ((930,2929),(973,2715),(1473,2500)):
    triples.append((m,2*t+(8*t-Q(u,1000))/20-m,Q(v,10000)))
for x,y,z in triples:
    slack.append((root(x)+root(y))**2/2-z)
ok(min(slack)>0)
print("Four-cover lower slacks, parts per trillion", [int(s*10**12) for s in slack])

source=check_output(['git','show','5da8e048f:research/zhu-coloring-game/example.py'])
output=check_output([executable,'-I','-O','-B','-W','error','-'],input=source).decode().splitlines()
ok(output.pop(0)=='p edge 4325 37959')
edges=set()
for entry in output:
    tag,x,y=entry.split()
    x,y=sorted([int(x),int(y)])
    ok(tag=='e' and 1<=x<y<=4325 and (x,y) not in edges)
    edges.add((x,y))
def sub(i,j):
    edges.remove(tuple(sorted([i,j])))
for u in (2,7):
    for pair in combinations([1]+list(range(u,u+5)),2):
        sub(*pair)
for d in (12,1450,2888):
    # Controls occupy d ... d+9. Reconstruct each descendant interval
    # by level and prefix, independently of the heap ancestor walk.
    U=list(range(d,d+3))
    A=list(range(d+3,d+6))
    B=list(range(d+6,d+10))
    for i in A:
        sub(i,d+9)
    W=B.copy()
    for t0 in range(d+10,d+1438,119):
        W.extend(range(t0,t0+7))
        for l in range(8):
            v=t0+7+14*l
            for i in range(v,v+10):
                for j in B: sub(i,j)
                if i<v+3:
                    for j in range(v+3,v+10): sub(i,j)
                    sub(i,v+10)
                elif i<v+9:
                    sub(i,v+11+(i-v-3)//2)
            W.extend(range(v+10,v+14))
            for s in range(v+10,v+14):
                for j in A: sub(j,s)
        for width in (1,2,4):
            for k in range(width):
                for l in range(k*8//width,(k+1)*8//width):
                    for j in range(10):
                        sub(t0+width-1+k,t0+7+14*l+j)
    for u in [1]+U:
        for w in W: sub(u,w)
ok(not edges and len(output)==37959)
print("DIMACS 4325 vertices and 37959 edges checked, zero omissions or extras")
