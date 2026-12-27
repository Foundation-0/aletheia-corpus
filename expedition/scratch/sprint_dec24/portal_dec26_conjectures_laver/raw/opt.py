import itertools
def solve(m,B):
 def vec(j):
  t=[0,1]
  while t[-1]<=B:
   t.append(t[-1]+1+(j-2)*(len(t)-1))
  return t[:-1]
 def add(x,t):return __import__('functools').reduce(int.__or__,(x<<a for a in t))&U
 U=(1<<(B+1))-1
 v=sum(1<<(z*((m-2)*z-(m-4))//2) for z in range(-45,46))&U
 X=add(v,[0,1])
 J=(U^add(X,[0,1]));J=(J&-J).bit_length()-1
 pairs={};ok=[]
 for j in range(3,12):
  x=add(v,vec(j))
  W=U^add(x,[0,1]);K=(W&-W).bit_length()-1
  for k in range(j,B+2):
   g=U^add(x,vec(k))
   if g:pairs[j,k]=g
   else:ok.append((j,k))
 sets=list(set(pairs.values()))
 mini=[]
 for w in sorted(sets,key=int.bit_count):
  if all(w&x!=x for x in mini):mini.append(w)
 cov={s:sum(1<<i for i,w in enumerate(mini) if w>>s&1) for s in range(B+1)}
 active=(1<<len(mini))-1
 seq=[]
 while active:
  k=max(cov,key=lambda k:(active&cov[k]).bit_count())
  seq.append(k);active&=~cov[k]
 return cov,mini,pairs,ok,seq
for m,B in [(5,923),(7,1722)]:
 C,M,F,O,S=solve(m,B)
 print(m,len(M),len(S),S,flush=True)
 D={g:p for p,g in F.items()}
 def pack(u):
  if not u:return []
  a=min(u,key=lambda v:sum(bool(v&w) for w in u))
  return [a]+pack([v for v in u if not v&a])
 P=pack(M)
 print(len(P),[D[w] for w in P],flush=True)
choices=[x for x in set(C.values()) if x and not any(x!=y and x&y==x for y in set(C.values()))]
mask=(1<<len(M))-1
def solveCover(U,d):
 if not U:return []
 if not d:return None
 rows=[i for i,w in enumerate(M) if U>>i&1]
 chosen=min(rows,key=lambda i:sum(1 for x in choices if x>>i&1))
 opts=sorted({x&U for x in choices if x>>chosen&1},key=int.bit_count,reverse=True)
 for x in opts:
  rem=solveCover(U^x,d-1)
  if rem is not None:return [next(j for j,y in C.items() if y&x==x)]+rem
 return None
print('options',len(choices))
print(solveCover(mask,25))
