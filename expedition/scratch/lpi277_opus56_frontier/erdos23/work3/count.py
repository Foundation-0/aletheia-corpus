import sys; sys.path.insert(0,'.')
from verify_erdos23 import *
import itertools
def lab(c5):
    n=0; srt={}
    reps=[()]
    for k in range(1,5):
        out=[]
        for g in reps:
            a=square(g,k)
            for row in product(range(3),repeat=k):
                if not any(bad(c5,a[i][j],row[i],row[j]) for j in range(k) for i in range(j)): out.append(g+row)
        reps=out; print(k,len(out))
    for w in [(0,1,5),(0,5,1),(0,0,0)]:
        m=0
        for g in reps:
            a=square(g,5); s=[sum(w[a[i][j]] for j in range(5) if j!=i) for i in range(5)]
            m+= all(s[i]>=s[i+1] for i in range(4))
        print(w,m)
    return reps
lab(True); lab(False)
