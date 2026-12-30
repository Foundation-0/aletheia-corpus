# For even r<=22: facts: x=0 -> y=r. x!=0: k even, 6<=k<=r-6 ; x not in R4: 8<=k<=r-8; |R4|=15
# moments: sum y^2 = 1024 r ; sum y^4 >= 1024(3r^2-2r). Find P = c4 y^4 + c2 y^2 + c0, c4<=0.
from itertools import product
def ys(r,lo):
    return [r-2*k for k in range(lo, r-lo+1) if k%2==0]
for r in range(0,23,2):
    y4=ys(r,6); y8=ys(r,8)
    if not y4:
        print(r,"no allowed k for x!=0 -> trivial"); continue
    best=None
    for c4 in [-1]:
        for c2 in range(0,200):
            for c0 in range(-2000,1):
                P=lambda y:c4*y**4+c2*y*y+c0
                m8=min([P(y) for y in y8],default=0)
                if y8 and m8<0: continue
                m4=min(P(y) for y in y4)
                U=c4*1024*(3*r*r-2*r)+c2*1024*r+1024*c0
                L=P(r)+15*min(m4,0)+ (1008*m8 if y8 else 0)
                # if y8 empty, all 1023 nonzero x must be in R4 -> but |R4|=15 <1023 contradiction directly
                if not y8:
                    best=("R4-capacity",); break
                if L>U:
                    gap=L-U
                    if best is None or gap>best[0]: best=(gap,c4,c2,c0,m4,m8)
            if best and best[0]=="R4-capacity": break
    print(r,best)
