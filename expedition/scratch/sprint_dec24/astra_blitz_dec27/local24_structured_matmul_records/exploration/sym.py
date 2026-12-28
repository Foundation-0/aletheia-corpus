import itertools,glob,re,json,fractions
def s(v):return (v+1)%3-1
def read(path):
 n=int(path.split('/')[1][3]);r=14 if n==3 else 30
 d=n*(n+1)//2
 U,V,C=[],[],[]
 def row(st,d):
  v=[0]*d
  for sign,x,j in re.findall(r'([+-]?)([0-9/]*+)[abm]([0-9]+)',st.replace(" ","")):
   h=fractions.Fraction(x or '1')
   v[int(j)-1]=s((-1 if sign=='-' else 1)*h.numerator*h.denominator)
  return v
 for l in open(path):
  if l.startswith('m'):
   a,b=re.findall(r'\(([^)]+)\)',l);U.append(row(a,d));V.append(row(b,d))
  if l.startswith('c'):C.append(row(l.split('=')[1],r))
 return n,list(zip(U,V,map(list,zip(*C))))
def test(n,A):
 ix=list(itertools.combinations_with_replacement(range(n),2))
 def entry(k,i,j):return int(ix[k]==tuple(sorted((i,j))))
 for i,j in itertools.product(range(len(ix)),repeat=2):
  for a,b in itertools.product(range(n),repeat=2):
   if s(sum(u[i]*v[j]*w[a*n+b] for u,v,w in A)-sum(entry(i,a,k)*entry(j,k,b) for k in range(n))):raise ValueError((i,j,a,b))
for path in glob.glob('refs/ss-*.txt')+['arab4']:
 if path=='arab4':
  n=4
  A=[[[s(dict(X).get(i,0)*(p*q if t==2 else 1)) for i in range(16 if t==2 else 10)] for t,X in enumerate([a,b,c])] for a,b,c,p,q in json.load(open('refs/ss4.json'))['rows']]
 else:n,A=read(path)
 test(n,A)
 with open('ss'+str(n)+('a' if path=='arab4' else '')+'.dat','w') as f:
  print('ss',n,len(A),file=f)
  for u,v,w in A:print(*u,*v,*w,file=f)
