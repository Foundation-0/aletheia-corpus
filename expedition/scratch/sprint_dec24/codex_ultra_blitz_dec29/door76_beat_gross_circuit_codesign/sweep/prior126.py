"""Two upper witnesses for the exponent-address interpretation of Table I, arXiv:2502.19406."""
import json

A = (0,7,8)
B = (0,37,43)
X = (2,6,1,5,4,3)
Z = (7,2,6,4,5,3)
ticks = [[] for _ in range(8)]
hx,hz=[],[]
for i in range(63):
    left=[(i+a)%63 for a in A]
    right=[63+(i+b)%63 for b in B]
    hx.append(set(left+right))
    for q,t in zip(left+right,X):
        ticks[t].append((126+i,q))
    right=[63+(i-a)%63 for a in A]
    left=[(i-b)%63 for b in B]
    hz.append(set(left+right))
    for q,t in zip(right+left,Z):
        ticks[t].append((q,189+i))
for row in ticks:
    if len({i for gate in row for i in gate})!=2*len(row):
        raise ValueError("collision")
clock={gate:i for i,row in enumerate(ticks) for gate in row}
for i,a in enumerate(hx):
    for j,b in enumerate(hz):
        if len(a&b)%2 or sum(clock[126+i,q]<clock[q,189+j] for q in a&b)%2:
            raise ValueError("orthogonality or transfer")

def verify(faults,side):
    if len(faults)!=9 or len({f[:2] for f in faults})!=9:
        raise ValueError("gate count")
    data=set()
    for t,row in enumerate(ticks):
        for c,z in row:
            ctrl,dst=(c,z) if side=="X" else (z,c)
            if ctrl in data:
                data.symmetric_difference_update([dst])
        for loc,gate,p in faults:
            if loc==t:
                if gate not in row or len(p)!=2 or side not in p or set(p)-{side,"I"}:
                    raise ValueError("Pauli location")
                data.symmetric_difference_update(i for i,v in zip(gate,p) if v==side)
    same,opposite=(hx,hz) if side=="X" else (hz,hx)
    # A propagating Pauli on its own type of ancilla commutes with readout.
    data.difference_update(range(126,189) if side=="X" else range(189,252))
    if max(data,default=0)>=126 or any(len(a&data)%2 for a in opposite):
        raise ValueError("nonzero detector")
    pivots={}
    for s in same:
        while s and min(s) in pivots:
            s=s^pivots[min(s)]
        if s:
            pivots[min(s)]=s
    rem=data
    while rem and min(rem) in pivots:
        rem=rem^pivots[min(rem)]
    if not rem:
        raise ValueError("stabilizer")
    return dict(faults=sorted(faults),final_data=sorted(data),upper=9)

xf=[(2,(138,12),"XI")]
for q in (57,18,6,124,31,74,75,0):
    xf.append(min((t,g,"XX") for g,t in clock.items() if g[0]==q))
zf=[(5,(53,216),"IZ")]
for q in (62,54,53,119,76,70,7,0):
    zf.append(max((t,g,"IZ") for g,t in clock.items() if g[1]==q))
print(json.dumps(dict(source="arXiv:2502.19406 Table I",A=A,B=B,x_times=X,z_times=Z,
                      X=verify(xf,"X"),Z=verify(zf,"Z")),indent=2))
