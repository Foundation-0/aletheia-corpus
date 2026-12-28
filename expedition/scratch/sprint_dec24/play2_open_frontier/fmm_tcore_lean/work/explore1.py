from common import *
for mode in range(3):
    S=slices(mode)
    R=[mrank(mat(S,x)) for x in range(256)]
    from collections import Counter
    print(mode, sorted(Counter(R[1:]).items()))
