import glob,collections,itertools
for f in sorted(glob.glob('a*H.alt')):
 n,d,w,m=map(int,f[1:-5].split('.')); h=w-d//2
 D=collections.defaultdict(list)
 for line in open(f):
  x,*hits=line.split(); D[tuple(sorted(map(int,hits)))].append(int(x,16))
 E=[k[0] for k in D if len(k)==1];R=[0,0,0,0]
 def clique(L,z):
  if z==1:return bool(L)
  return any(clique([y for y in L[i+1:] if (x&y).bit_count()<=h],z-1) for i,x in enumerate(L))
 for i in E:
  R[0]+=1
  if clique(D[i,],2): R[1]+=1
 for pair in list(D):
  if len(pair)!=2:continue
  a,b=pair
  L=D.get((a,),[])+D.get((b,),[])+D[pair]
  if len(L)>=3:
   R[2]+=1
   if clique(L,3):R[3]+=1
 print(f,R, max(map(len,D.values()),default=0))
