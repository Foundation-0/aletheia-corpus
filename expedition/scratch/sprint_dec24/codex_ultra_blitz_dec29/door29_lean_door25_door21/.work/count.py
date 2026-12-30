import sys, json, math,itertools
for n in [2,4,6,7,8]:
 h={2:6,4:12,6:12,7:18,8:30}[n]
 A={tuple(a):c for a,c in json.load(open(f'.work/{n}.json'))}
 d = 5 if n==6 else (0 if n<6 else n)
 for k in [h,h-1]:
    rows=[]; terms=[]
    for a,v in A.items():
        for j in (range(n) if d==n else [n-1]):
            t=a[:j]+a[j+1:]; s=a[j]
            if max(t)>k or s>n*h-(n-1)*k: continue
            u=tuple(k-x for x in (t[::-1] if n>=6 else t))+(n*h-(n-1)*k-s,)
            rows.append((t,s))
            if (u if d!=n else tuple(sorted(u))) in A:terms.append((t,s))
    print(n,k,'active',len(rows),'terms',len(terms))
