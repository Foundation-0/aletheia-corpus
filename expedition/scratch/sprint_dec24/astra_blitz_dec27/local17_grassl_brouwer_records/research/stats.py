import collections,glob,re
for f in sorted(glob.glob('sources/a*H')):
 n,_,w,m=map(int,re.findall(r'\d+',f))
 try: xs=[int(x,16) for x in open(f).read().split()[1:]]
 except: continue
 deg=[sum(x>>j&1 for x in xs) for j in range(n)]
 if w==7 or n>=55: 
  g=8 if w==7 else 7
  c=collections.Counter(''.join(str(k) for k in sorted([(x>>i&((1<<g)-1)).bit_count() for i in range(0,n,g)],reverse=True) if k) for x in xs)
  print(n,w,len(xs),min(deg),max(deg),c.most_common(8))
 else: print(n,w,len(xs),min(deg),max(deg))
