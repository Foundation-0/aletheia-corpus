exec(open('lp.py').read())
for k in [4,5]:
 L=[]
 for x in range(1,256):
  for y in range(x+1,256):
   if y>x^y: continue
   a=tuple(sorted(map(int,r[[x,y,x^y]])))
   if sum(max(k,v) for v in a)>16:continue
   l=rank(np.vstack([M[x],M[y]]));m=rank(np.hstack([M[x],M[y]]))
   L.append((a,l,m))
 print(Counter(L))
