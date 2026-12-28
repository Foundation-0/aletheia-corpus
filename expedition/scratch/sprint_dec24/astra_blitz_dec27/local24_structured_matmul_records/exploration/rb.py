exec(open('analysis3.py').read().split('for p in sys.argv')[0])
def pairs(nodes):return {norm(add(a,b,k)) for a,b in itertools.combinations(nodes,2) for k in [1,-1]}
def test(x):
 ins={tuple(int(i==j) for j in range(len(x[0]))) for i in range(len(x[0]))}
 nodes=set(map(norm,x))|ins
 def extend(used):
  while True:
   reach=used|(pairs(used).intersection(nodes))
   if reach==used:return used
   used=reach
 u=extend(ins)
 if u==nodes:return (len(nodes)-len(ins),0)
 for h in pairs(u)-nodes:
  if len(extend(u|{h}))==len(nodes)+1:return (len(nodes)-len(ins),1)
 return (len(nodes)-len(ins),2)
def run():
 lines=open('rall').readlines()
 out=[]
 for i in range(234):
  rows=[tuple(map(int,r.split())) for r in lines[16*i+2:16*i+16]]
  u,v,w=[[row[a:b] for row in rows] for a,b in [(0,6),(6,12),(12,None)]]
  a=test(u);b=test(v);c=len(set(map(norm,w)))-sum(sum(map(abs,x))==1 for x in w)
  out.append((sum(a)+sum(b)+c+5,i+1,a,b,c))
 print(Counter(x[0] for x in out))
 print(*sorted(out)[:30],sep='\n')
run()
