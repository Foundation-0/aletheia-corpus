"""One exact query against a growing bank of keys, with aged graph propagation."""
from fractions import Fraction as F
from functools import cache

A, unit = 2048, 8192
query = (A,-A,0,1,1)


def quant(x,p):
    # RNE in the normal range of these examples. p includes the leading bit.
    if not x:
        return 0
    t = abs(F(x))
    m = t.numerator.bit_length()-t.denominator.bit_length()
    m -= t < F(2)**m
    step = F(2)**(m+1-p)
    return round(x/step)*step


def slices(v):
    # As in the local k=6, b=9 Ozaki split for short dot products.
    m = next(i for i in range(-20,20) if max(map(abs,v)) <= F(2)**i)
    for i in range(6):
        h = F(2)**(m-9-10*i)
        part = [round(x/h)*h for x in v]
        yield part
        v = [x-y for x,y in zip(v,part)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


@cache
def scores(d,hide):
    q = query
    k = (A-(1+F(d,4096))/A,A,0,1,F(1,unit))
    if hide:
        q,k = [(x,z,y,u,v) for x,y,z,u,v in (q,k)]
    def rotate(v,h):
        x,y,*r = v
        return [(x+y)*h,(x-y)*h,*r]
    def rounded(q,k,p):
        return dot([quant(x,p) for x in q],[quant(x,p) for x in k])
    oz = sum(dot(x,y) for i,x in enumerate(slices(q))
             for j,y in enumerate(slices(k)) if i+j<6)
    return tuple(F(unit*t) for t in (
        dot(q,k),rounded(q,k,11),rounded(q,k,8),rounded(q,k,24),
        rounded(rotate(q,1),rotate(k,F(1,2)),11),oz))


def panel(g,hide,rare,attack):
    # J=[[r,g],[0,r]], r=2047/2048. Read (1,1) J^j (0,t)^T.
    # Compare against a score zero with index -1, before softmax.
    print('g hidden stride positive_at',g,hide,rare,attack)
    print('N | exact f16 bf16 f32 frame oz6 tie-only upper-bound sidebit | #guard #tight #sidebit')
    tops = [(0,-1)]*6
    routed = tight = side = 0
    top_guard = best_side = (0,-1)
    first = [None]*6
    ties = 0
    best_tie = (0,-1)
    old = 1
    for j in range(2048):
        d = 1 if j%rare==rare-1 else 4+(37*j)%23
        if j==attack:
            d = -1
        # Rescale all scores by 8192 * 2048^j. Earlier index wins ties.
        num = old*(2047+2048*g*j) if j else 1
        if j:
            old *= 2047
        bias = 512 << (11*j)
        tops = [(v<<11,i) for v,i in tops]
        best_tie = best_tie[0]<<11,best_tie[1]
        best_side = best_side[0]<<11,best_side[1]
        top_guard = top_guard[0]<<11,top_guard[1]
        parts = scores(d,hide)
        if any(t.denominator!=1 for t in parts):
            raise ValueError('change score scale')
        y = [num*t.numerator-bias for t in parts]
        if y[4]>tops[4][0]:
            ties,best_tie = 0,(0,-1)
        if y[4]>=tops[4][0]:
            ties += 1
            if y[0]>best_tie[0]:
                best_tie = y[0],j
        for i,x in enumerate(y):
            if x>tops[i][0]:
                tops[i] = x,j
        # Aligned frame: only z is rounded, |error| <= 4/8192.
        # Broken pairing: use the whole known input range t <= 3/8192.
        bound = 3*num-bias if hide else y[4]+4*num
        tight += min(bound,3*num-bias)>=0
        # Extra information outside the rounded payload. Positive-key comparison
        # with A-1/A can use integer order on the original dyadic significand.
        if A*A*4096-(4096+d) > A*A*4096-4096 and 3*num>=bias:
            side += 1
            if y[0]>best_side[0]:
                best_side = y[0],j
        for i,(_,winner) in enumerate(tops):
            if first[i] is None and winner!=tops[0][1]:
                first[i] = j+1
        if bound>=0:
            routed += 1
            if y[0]>top_guard[0]:
                top_guard = y[0],j
        if j+1 in (64,128,256,512,1024,2048):
            replay = best_tie[1] if ties+(tops[4][0]==0)>1 else tops[4][1]
            print(j+1,*[v for _,v in tops],replay,top_guard[1],best_side[1],routed,tight,side)
    print("first disagreement N",*first)


if __name__ == '__main__':
    print('d hidden | exact f16 bf16 f32 frame oz6, in units of 1/8192')
    for d in (-1,1,4,11):
        for h in (False,True):
            print(d,h,*scores(d,h))
    for case in [(0,False,128,None),(1,False,128,None),(1,False,128,255),
                 (1,True,128,255),(1,False,1,None)]:
        panel(*case)
