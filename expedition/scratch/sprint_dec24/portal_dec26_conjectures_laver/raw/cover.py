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
 for j in range(3,J+2):
  x=add(v,vec(j))
  W=U^add(x,[0,1]);K=(W&-W).bit_length()-1
  print('stop',j,K)
  for k in range(j,max(K,j)+2):
   g=U^add(x,vec(k))
   if g:pairs[j,k]=g
   else:ok.append((j,k))
 print('pairs',len(pairs),J,len(ok),ok)
 print('last',max(((w&-w).bit_length()-1,k) for k,w in pairs.items()))
 print('forced',[(k,w.bit_length()-1) for k,w in pairs.items() if w.bit_count()==1])
 sets=list(set(pairs.values()))
 mini=[]
 for w in sorted(sets,key=int.bit_count):
  if all(w&x!=x for x in mini):mini.append(w)
 print('minimal',len(mini),[w.bit_count() for w in mini][:30])
 cov={s:sum(1<<i for i,w in enumerate(mini) if w>>s&1) for s in range(B+1)}
 active=(1<<len(mini))-1
 seq=[]
 while active:
  k=max(cov,key=lambda k:(active&cov[k]).bit_count())
  seq.append(k);active&=~cov[k]
 print('greedy',len(seq),seq)
 return cov,mini,pairs,ok
if __name__=='__main__':
 for m,B in [(5,923),(7,1722)]:solve(m,B)
