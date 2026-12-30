import sys
seen=set()
with open(sys.argv[1]) as f:
 while line:=f.readline():
  slug,p,L,mx,w,dim,bad,rounds,nmax=line.split()
  p,L,mx,w,dim=map(int,(p,L,mx,w,dim))
  tail=[f.readline()for _ in range(1+mx*2+dim)]
  n=p*L; k=n-2*p*mx; scores=list(map(int,tail[0].split()))
  if n==144 and w==6:
   scores[13:19]=[11]*6
  if n==150 and w==8:scores[25:31]=[12]*6
  if n==128 and w==7:scores[31:33]=[9]*2
  if scores[k]==0 and not any(scores[k:k+5]):continue
  if dim>=6 and ((L==8 and n>105) or L==20):continue
  if w==7 and L==8 and n>=128:continue
  tail[0]=' '.join(map(str,scores))+'\n'
  print(slug,p,L,mx,w,dim,4,180,0)
  print(*tail,sep='',end='')
