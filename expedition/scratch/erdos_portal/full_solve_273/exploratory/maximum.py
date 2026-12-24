from collections import defaultdict
def distribution(ps):
 D={1:10**15}
 for p,a,t in ps:
  H=defaultdict(int)
  for x,v in D.items():
   for j in range(p==2,a+1):
    w=v if j==0 else v//((p-t)*p**(j-1))
    if j<a:w-=v//((p-t)*p**j)
    H[x*(j+(p!=2))]+=w
  D=H
 return D
for v in [[8,5,3,2,1,1,1,1],[6,4,2,1,1,1,1,1,1,1],[9,6,4,3,2,2,1,1,1,1,1,1,1,1,1]]:
 P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
 T=[0,0,2,3,5,6,8,9,11,14,15,18,20,21,23]
 D=distribution(list(zip(P,v,T)))
 for q in [17,23,29,37,47,59,73,89,101,127,151,197]:
  print(q,sum(w*max(0,n-q//2)for n,w in D.items())//(q-q//2)//10**9)
 print()
