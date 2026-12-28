from fast import *
def bc(n,d,b,even):
 for t in range(1,b.bit_length()):
  j=b//(2**t)
  for l in range(1,n-t+2):
   if even and 2*l>n-t+1:break
   def v(x):
    s=C(n,t-1)*C(n-t+1,l)
    c=C(n-x,t-1)*(C(n-t+1,l)+K(n-t+1,2,l,min(x,n-t+1)))//2
    return b*b*c-s*((2*j+1)*b-2**t*j*(j+1))
   yield (t-1,l),[v(x) for x in [0,*range(d,n+1,2 if even else 1)]]
def sub(n,d,b,even):
 rr=qlp(n,d,2)
 if even:rr=[r[:1]+r[1::2] for r in rr]
 cc=list(bc(n,d,b,even))
 # column generation
 rc=[]
 while True:
  v,u=solve(rr+[r for i,r in rc])
  if v<b:
   print(n,d,b,even,float(v),[(i if i<=n else rc[i-n-1][0]) for i,x in u],flush=True);return True
  # pick new via violation dual basis
  # placeholder
  if rc:return False
  rc=cc
for n,d,b in [(18,4,6551),(19,4,13102),(24,6,24106),(26,4,1198368),(27,4,2396736),(28,6,291269)]:
 sub(n,d,b,True)
 sub(n-1,d-1,b,False)
