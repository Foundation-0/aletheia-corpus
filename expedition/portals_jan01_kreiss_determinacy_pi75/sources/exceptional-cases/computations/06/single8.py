"""Find and replay E8 generation without two-degree elimination. Python 3.12."""
from generate8 import *
assert n == 8 and __debug__
G={twist(x,14) for x in anchors(7,1449)}
dual_tests=[(5,777777,7),(7,677777,3),(4,7777777,5),
            (6,6777777,2),(3,66677,1),(2,22222,7)]
S=set()
A=set()
steps=[]
def put(op,X):
    if not X:return
    steps.append(op)
    S.update(X)
def bounds(x):
    return -8<=x[p]<=27 and all(0<=x[i]<=7 for i in L)
def layer(op):
    if op[0]=='r' and (op[1] not in S or not bounds(op[1])):return False
    out=set(members(op,S,2))-S
    if not out:return True
    if len({degree(u) for u in out})!=1:return False
    put(op,out)
    return True
def shift(x,e):
    if x not in S or not bounds(x):return False
    y=twist(x,e)
    if y in S:return True
    if not shift_allowed(y if e>0 else x,A):return False
    put(('l',x,e),[y])
    return True
def activate():
    while len(A)<6:
        i,b,t=dual_tests[len(A)]
        x=twist(w(b),t)
        if not (x in S and twist(x,-1) in S):return
        assert shift_allowed(x,A|{i}) and nonzero_euler(x,i)
        steps.append(('d',x,i))
        A.add(i)
def finish():
    path='single8.cert'
    Path(path).write_text(''.join(json.dumps(op,separators=(',',':'))+'\n' for op in steps))
    R=set()
    assert all(op[0] in 'krld' for op in steps)
    replay(path,R,2)
    assert S==R and len(G)==240 and G<=R
    print('Generation verified with only single-degree, adjacent twists and dual tests.')
    print('All targets:',len(G),'step counts:',Counter(op[0] for op in steps))
    sys.exit(0)
def progress():
    print('known',len(S),'reached',len(S&G),'dual',len(A),flush=True)
    if G<=S:finish()
bk=[('k',i,t) for i in range(9) for t in range(29)]
rtags=(1,2,7,8,88)
remaining=bk[:]
visited=set()
while True:
    old=len(S),len(A)
    fresh=sorted(x for x in S-visited if bounds(x))
    visited.update(fresh)
    for x in fresh:
        remaining.extend(('r',x,b) for b in rtags)
    # Cheap steps first. An input that fires never needs to be tested again.
    for x in sorted(visited):
        for e in (-1,1):shift(x,e)
    activate()
    keep=[]
    for op in remaining:
        if not layer(op):keep.append(op)
    remaining=keep
    activate()
    progress()
    if old==(len(S),len(A)):break
raise RuntimeError('incomplete: '+str(sorted(G-S)))
