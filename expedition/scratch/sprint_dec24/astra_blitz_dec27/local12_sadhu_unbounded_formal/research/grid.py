from pathlib import Path
d=Path("deliverable/data")
A={}
for path in ["found","found2","found3","found5"]:
 for line in Path(path).read_text().splitlines():
  l,q,*w=map(int,line.split())
  A.setdefault((l,q),w)
A[1,0]=A[1,0][:28]
base={}
def add(l,q):
 return any((l-i-3*j,q-18*j) in base for j in range(q//18+1) for i in range(l-3*j))
for l,q in sorted(A):
 if not add(l,q):base[l,q]=A[l,q]
(d/'bases.txt').write_text(''.join(' '.join(map(str,[l,q]+vals))+'\n' for (l,q),vals in base.items()))
print(len(base))
with (d/'grid.tsv').open('w') as f:
 print('lambda','c','n','prediction','status','lower','upper',sep='\t',file=f)
 for l in range(1,9):
  for q in range(6*l):
   c=3*q+2;n=30*l-c;p=4*n+2*q
   if add(l,q):s='exact';lo=hi=p
   elif l==1 and q==1:s='failure';lo=hi=100
   elif l==1:s='failure';lo=4*n;hi=min(p-1,max(4*n,3*n+23,(86*n+484)//26,(7*n+28)//2))
   elif q==6*l-1 or (q==6*l-2 and l%3==2):s='failure';lo=4*n;hi=p-1
   else:s='open';lo=p-2;hi=p
   print(l,c,n,p,s,lo,hi,sep='\t',file=f)
bip=[x for x in range(16) if (x&3==3) != (x&12==12)]
(d/'biplane.txt').write_text(' '.join(str(sum(1<<(x^i) for i in bip)) for x in range(16))+'\n')
