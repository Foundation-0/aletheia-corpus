# local columns at depth D: T-times and F-times of X0,X1,Z0,Z1; find interval weights w: compatible pairs sum<=0, columns sum>=1
import itertools,sys
D=5
def cols(D):
    S=set()
    for T in itertools.permutations(range(D),4):
        for F in itertools.permutations(range(D),4):
            if any(a==b for a,b in zip(T,F)): continue
            if all((T[x]<T[z])==(F[x]<F[z]) for x in(0,1) for z in (2,3)):
                S.add(tuple(tuple(sorted(p)) for p in zip(T,F)))
    return S
