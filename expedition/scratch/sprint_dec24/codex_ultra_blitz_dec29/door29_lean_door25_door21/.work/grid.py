import math,json,sys,itertools
sys.path.insert(0,sys.argv[1])
import verify_door21_killing_cartan_collapse as v
for n,h in [(6,12),(7,18),(8,30)]:
 d=5 if n==6 else n; r=v.roots(n); W=v.axes(n)
 P=[[v.dot(x,y)//4 for y in W] for x in r]
 print(n,len(P),P[:5])
 def grid():
    ss=n*h//2 if n<8 else 60
    for j in range(ss+1):
        for b in v.parts(j,d,0,ss,1):
            for z in (range(ss-j+1) if n==6 else [None]):
                yield b+(() if z is None else (z,))
 X=list(grid());print('all',len(X),flush=True)
 def ev(t):return all(sum(a*b for a,b in zip(x,t)) for x in P)
 for shift in ([0,-2,-4,-6,-8] if n<8 else [0,1]):
    G=[]
    for a in X:
        y=tuple(x+shift for x in a)
        if ev(y):G.append(y)
    print(shift,len(G),G[:3],flush=True)
