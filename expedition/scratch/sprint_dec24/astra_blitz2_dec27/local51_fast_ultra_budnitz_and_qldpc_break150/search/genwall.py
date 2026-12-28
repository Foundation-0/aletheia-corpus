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
 assert set(map(len,C.values()))=={2}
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
 assert len(loc)==23
 for k in range(1,6):
    for J in combinations(range(36),k):
        if sum(q//p in J for q in terms)%2 and not any(sum(pi[j] in J for j in row)%2 for row in A):return dict(twist=rec['twist'], blocks=J, terms=sorted((q//p,loc[q]) for q in terms))
data = [test(json.load(open(f))) for f in sys.argv[1:]]
with open('../deliverable/data/search_obstructions.json','w') as dest:
 print(json.dumps(data,indent=1),file=dest)
