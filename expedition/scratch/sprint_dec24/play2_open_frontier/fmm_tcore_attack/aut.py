exec(open("small.py").read())
def product(A,B):
 return [sum(int(x)<<j for j,x in enumerate(y)) for y in X[A]@X[B]%2]
gens=[]
for g in G[0]:
 u=[g[1<<j] for j in range(8)]
 u[4]=g[17]^g[1]
 idx=[1<<j for j in range(8)];idx[7]=130 if Z[:,128].sum()!=16 else 128
 v=[g[256+x]-256 for x in idx]
 if idx[7]==130:v[7]^=v[1]
 a,b=product(range(256),u),product(range(256),v)
 if a==list(range(256)):continue
 S=N[a][:,b]
 Q=(N@(1<<np.arange(8))).flatten()
 w=[int(S.reshape(-1,8)[list(Q).index(1<<j)]@(1<<np.arange(8))) for j in range(8)]
 print(u,v,w,np.array_equal(S,N@X[w]%2))
 if np.array_equal(S,N@X[w]%2):gens.append([u,v,w])
json.dump(gens,open('aut.json','w'))
