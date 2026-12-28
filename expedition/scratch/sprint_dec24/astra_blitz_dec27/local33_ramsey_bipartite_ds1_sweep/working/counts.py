exec(open('vo.py').read().split('report(g);')[0])
for p in [41,61,73,89,101]:
 sq={x*x%p for x in range(1,p)}
 a=[{(x+y)%p for y in sq} for x in range(p)]
 print(p,[(k,len(list(cl(a,set(range(p)),k))),sum(len(set.intersection(*(a[x] for x in c)))>=2 for c in cl(a,set(range(p)),k-2)))for k in [4,5,6]])
