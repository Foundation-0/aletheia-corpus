import glob
for file in glob.glob('*.g6'):
 for ix,line in enumerate(open(file)):
  d=[ord(x)-63 for x in line.strip()]
  n=d[0];s=1
  if n==63:n=d[3]+64*d[2];s=4
  G=[['.' for x in range(n)] for y in range(n)]
  bits=iter(''.join(f'{v:06b}' for v in d[s:]))
  for y in range(n):
   for x in range(y):G[x][y]=G[y][x]=next(bits)
  t=[r.count('1') for r in G]
  name=file[:-3]+'.'+str(ix)
  print(name,n,min(t),max(t))
  open(name,'w').write(''.join(''.join(r)+'\n' for r in G))
