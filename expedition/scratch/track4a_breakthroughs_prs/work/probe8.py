import sys
sys.path.insert(0, '.')
from o2lib import *
from fastsnf import snf_invariants
b = 9
print('b', G[b], 'order', order(b))
for a in (1, 2, 4, 16, 19): print('elt', a, G[a], 'ord', order(a))
S = sym_lap(b)
So = restrict(S, -1); Se = restrict(S, 1)
for (a, c) in ((1, 1), (1, 2)):
    Da = restrict(diffm(a), -1); Dc = restrict(diffm(c), -1)
    print('pair', (a, c))
    Sn = So
    for n in range(1, 15):
        M = mat_mul_int(Dc, mat_mul_int(Sn, Da))
        d = snf_invariants(M)
        print(' n', n, 'rank', len(d), 'top', d[-8:] if (a,c)==(1,1) else d[-4:])
        Sn = mat_mul_int(Sn, So)
