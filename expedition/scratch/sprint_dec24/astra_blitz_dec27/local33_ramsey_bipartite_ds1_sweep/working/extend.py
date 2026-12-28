exec(open('vo.py').read().split('report(g);')[0])
def extra(a,sets,edge):
 n=len(a);z=len(sets)
 r=[a[i]|{n+j for j,t in enumerate(sets) if i in t} for i in range(n)]+[t|{n+j for j in range(z) if i!=j and edge(i,j)} for i,t in enumerate(sets)]
 return r,[set(range(n+z))-{i}-r[i] for i in range(n+z)]
def fail(a,m,near=True):
 b=set(range(len(a)))
 for c in cl(a,b,m-2):
  s=b.intersection(*(a[i] for i in c))
  if len(s)>=2 and (near or any(a[i]&s for i in s)):return c,s
for sets,edge,m,n in [([g[0]-g[4],g[4]-g[0]],lambda i,j:True,5,8),([g[0]|{0},g[1]|{1}],lambda i,j:True,6,7),([set()]*6,lambda i,j:i//2!=j//2,5,9)]:
 r,b=extra(g,sets,edge)
 print(m,n,fail(r,m),fail(b,n))
r,b=extra(g,[{i for i in range(64) if a>>i&1} for a in [0x3ffff333f333f333,0xfcccfccccffffccc]],lambda i,j:False)
print('J67',fail(r,6),fail(b,7))
P=[{i for i in range(64) if a>>i&1} for a in [0x1e00e100e100e100,0xe1001e001e001e00,0x1eeee11100000000,0xe1111eee00000000]]
r,b=extra(g,P+[set()],lambda i,j:i//2!=j//2)
print('J5K8',fail(r,5),fail(b,8,False))
P.extend([{i for i in range(64) if a>>i&1} for a in [0xee0011e100e100,0x1100ee1e001e00]])
r,b=extra(g,P,lambda i,j:i//2!=j//2)
print('J5K8b',fail(r,5),fail(b,8,False))
f=open('coreout2').read().splitlines()
r,b=extra(g,P[:4]+[set()]*7,lambda i,j:int(f[max(i,j)][min(i,j)]))
print('J5K9',fail(r,5),fail(b,9,False))
