from binbase import *
for n,d,b in [(18,4,6551),(19,4,13102),(24,6,24106),(26,4,1198368),(27,4,2396736),(28,6,291269)]:
 for more in [False,True]:
  for m in [b,b-1,b-2]:
   r=qlp(n,d,2);cc=[(i,t) for i,t in bc(n,d,m,False) if i[1]==1 or i[0]==0 or more and sum(i)==n]
   v,u=solve(r+[a for i,a in cc])
   print(n,d,m,more,float(v),[i if i<=n else cc[i-n-1][0] for i,x in u],flush=True)
