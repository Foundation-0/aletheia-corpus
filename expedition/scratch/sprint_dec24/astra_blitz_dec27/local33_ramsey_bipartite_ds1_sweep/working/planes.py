exec(open('vo.py').read().split('report(g);')[0])
from collections import Counter
V=set(range(64))
def info(a):
 return tuple(len(list(cl(r,a,k))) for r,k in [(g,3),(g,4),(h,5),(h,6)])
def plane(i,s=0):
 return {x for x in V if (i&x).bit_count()%2==s}
print(Counter(info(plane(i)) for i in range(1,64)))
print(Counter(info(plane(i)&plane(j)) for i in range(1,3) for j in range(i+1,64)))
