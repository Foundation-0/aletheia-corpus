exec(open('triple.py').read().split('A,B=opt')[0])
def search4(h,log):
 bad=set(p for r in log for p in itertools.combinations(r,3))
 nbr={i:{j for row in h if i in row for j in row} for i in range(n)}
 tuples={(i,) for i in range(n)}
 for size in [2,3,4,5]:
  opts=set()
  for t in tuples:
   for q in set().union(*(nbr[v] for v in t))-set(t):
    r=tuple(sorted(t+(q,)))
    if r in opts or any(v in bad for v in itertools.combinations(r,3)):continue
    if rank([v for v in h if set(r).isdisjoint(v)])==57-size:opts.add(r)
  print(size,len(opts),flush=True)
  if not opts:break
  tuples=opts
 return sorted(tuples)
A,B=search4(a,z),search4(b,x)
for _ in range(80):
 X,Z=random.choice(A),random.choice(B)
 if not set(X).isdisjoint(Z):continue
 cols=[i for i in range(n) if i not in X+Z]
 u,v=[[[cols.index(i) for i in r if i in cols] for r in h if set(s).isdisjoint(r)] for h,s in [(a,X),(b,Z)]]
 code=f"{len(cols)} {len(u)} {len(v)} {max(map(len,u+v))}\n"+''.join(' '.join(map(str,[len(r)]+r))+'\n' for r in u+v)
 report=subprocess.check_output(['./certify'],input=code,text=True)
 if report.count(f'limit 10 ')==2 and 'k 10 ' in report:
  print('success',X,Z,report,flush=True)
  open(f+'.ext','w').write(code)
  break
