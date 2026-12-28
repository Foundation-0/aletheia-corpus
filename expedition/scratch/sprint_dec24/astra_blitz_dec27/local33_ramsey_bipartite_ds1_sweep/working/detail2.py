exec(open('hit.py').read().replace("print([(i,j)","E=set([(i,j)"))
from collections import Counter
V=set(range(17));L=[set(combinations(T,2)) for T in combinations(range(17),3) if all(i in a[j] for i,j in combinations(T,2))]
print('H',len(E),len(L),Counter(len(T&E) for T in L),Counter(sum(T&E=={e} for T in L) for e in E))
print('unhit',[(i,sum(T&E=={i} for T in L)) for i in sorted(E) if not any(T&E=={i} for T in L)])
