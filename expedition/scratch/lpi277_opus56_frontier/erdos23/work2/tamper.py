import sys;sys.path.insert(0,'.')
import verify_erdos23 as V, io, contextlib, copy
def fails(fn):
    try:
        with contextlib.redirect_stdout(io.StringIO()): fn()
    except RuntimeError as e: return str(e)
    return None
r=[]
o=V.CUTS49;V.CUTS49=[(t,s,l+(i==0)) for i,(t,s,l) in enumerate(o)];r.append(fails(V.theorem_a));V.CUTS49=o
o=V.BLOCKS49;V.BLOCKS49=copy.deepcopy(o);V.BLOCKS49[0][1][3][3]-=10**9;V.BLOCKS49[1][1][0][0]-=1;r.append(fails(V.theorem_a));V.BLOCKS49=o
o=V.THRESH25;V.THRESH25=V.Q(1,4000);r.append(fails(V.theorem_b));V.THRESH25=o
print(r);print('tamper tests rejected:',all(r))
