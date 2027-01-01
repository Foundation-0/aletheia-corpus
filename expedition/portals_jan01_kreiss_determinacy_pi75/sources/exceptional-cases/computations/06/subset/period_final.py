"""Verify the three E8 positive outputs after one-degree saturation."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from generate8 import *
goals=[
 ((11777,10),32,[(-1,177,12,7),(1,377,11,8)]),
 ((2677,8),29,[(1,277,10,1),(1,12,12,2),(-1,227,10,8)]),
 ((1157,8),27,[(-1,15,10,7),(1,35,9,8),(1,26,10,88)])
]
S=set()
seen=set()
waiting=[('k',i,t) for i in range(8) for t in range(29)]
def bounded(x):return -8<=x[p]<=27 and all(0<=x[i]<=7 for i in L)
def close(allow_shift):
    global waiting
    while True:
        old=len(S)
        new=sorted(x for x in S-seen if bounded(x))
        seen.update(new)
        for x in new:
            waiting.extend(('r',x,b) for b in [1,2,7,8,88])
            if allow_shift:
                for e in [-1,1]:
                    y=twist(x,e)
                    if y not in S and shift_allowed(y if e>0 else x,set()):S.add(y)
        pending=[]
        for op in waiting:
            U=set(members(op,S,1))-S
            if len({degree(x) for x in U})<=1:S.update(U)
            else:pending.append(op)
        waiting=pending
        if len(S)==old:break
def check(goal,lo,inputs,show=True):
    row={}
    for c,a,t,b in inputs:
        x=twist(w(a),t)
        if x not in S:return False
        U={y:m for y,m in members(('r',x,b),S,1).items() if y not in S}
        assert all(m==1 for m in U.values()) and {degree(y) for y in U}=={lo,lo+1}
        if any(degree(y) not in [lo,lo+1] for y in U):return False
        if show:print('source',label(x),b,'remaining',[(label(y),m,degree(y)) for y,m in U.items()])
        for y,m in U.items():row[y]=row.get(y,0)+c*m*(1 if degree(y)==lo else -2)
    return {y:m for y,m in row.items() if m}
close(True)
assert len(S)==1397
print('rectangle',len(S))
waiting.extend(('k',8,t) for t in range(15))
close(False)
assert len(S)==1645
for (goal,lo,inputs),newsize,weight in zip(goals,[1659,1680,1713],[2,1,2]):
    x=twist(w(goal[0]),goal[1])
    print('known',len(S),'outstanding',[label(twist(y,15)) for y in Q[8] if twist(y,15) not in S])
    assert x not in S
    row=check(goal,lo,inputs)
    assert row=={x:weight}
    print('single positive coefficient',label(x),weight)
    S.update(row)
    close(False)
    assert len(S)==newsize
assert all(twist(y,15) in S for y in Q[8])
print('Final count',len(S),'all 21 weights in J(15) verified.')
