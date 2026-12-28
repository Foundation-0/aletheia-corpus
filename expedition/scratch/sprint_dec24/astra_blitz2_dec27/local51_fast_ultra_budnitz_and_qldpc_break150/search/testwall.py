import sys
sys.path.insert(0,'../deliverable/src/python')
from search_audit import *
def test(rec):
 p=rec['p']
 A,pi=template(6,rec['twist'],rec['shifts'])
 terms=rec['Z']
 C=defaultdict(list)
 for q in terms:
    j,z=divmod(q,p)
    for i,r in enumerate(A):
        if j in r:C[(i,(z-r[j])%p)].append(q)
 print(Counter(map(len,C.values())))
 mats=[template(6,rec['twist'],[int(i==j) for j in range(6)])[0] for i in range(6)]
 loc={terms[0]:(0,)*6}
 while 1:
    n=len(loc)
    for (i,r),Q in C.items():
        if len(Q)!=2:continue
        q,z=Q
        if q not in loc:q,z=z,q
        if q in loc:
            add=tuple(x+m[i][z//p]-m[i][q//p] for x,m in zip(loc[q],mats))
            if z in loc and add!=loc[z]:print("fail",z,add,loc[z]);return
            loc[z]=add
    if len(loc)==n:break
 print(len(loc),[(q//p,loc[q]) for q in terms if q in loc])
 for k in range(1,6):
    for J in combinations(range(36),k):
        if sum(q//p in J for q in terms)%2 and not any(sum(pi[j] in J for j in row)%2 for row in A):print('odd dual',J);return
for f in sys.argv[1:]:
 try:r=json.load(open(f))
 except:continue
 if r['found']:test(r)
