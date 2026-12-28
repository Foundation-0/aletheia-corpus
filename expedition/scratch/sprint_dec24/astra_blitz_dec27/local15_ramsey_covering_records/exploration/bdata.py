import re
s=open('sources/book-ramsey').read().split('2026-12-27</td>')[0]
for m,n,cell in re.findall('href="/constants/book-ramsey-(\\d+)-(\\d+)"(.*?)</a>',s):
 v=re.findall('\\$(\\d+)\\$',cell)
 if len(v)==2:
  a,b=map(int,v); m=int(m); n=int(n)
  print(m,n,a,b, "slack",2*(m+n)+1-a,[(d,d*(m-1)+(a-d-1)*(n-1)-(a-1)*(a-2)+3*d*(a-1-d)) for d in range(1,a) if (a*d)%2==0 and d*(m-1)+(a-d-1)*(n-1)>=(a-1)*(a-2)-3*d*(a-1-d)])
