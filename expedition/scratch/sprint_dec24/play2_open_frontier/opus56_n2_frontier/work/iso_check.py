import json, pynauty
def lift(w):
    base=[0]
    for x in w: base.append(base[-1]+x)
    E=[]
    for i in range(8):
        j=(i+1)%8
        for x in range(w[i]):
            for y in range(w[j]): E.append((base[i]+x, base[j]+y))
    return base[-1], E
def cert(n,E):
    adj={i:[] for i in range(n)}
    for u,v in E: adj[u].append(v); adj[v].append(u)
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adj))
ext=[r for r in json.load(open('extremal_T7_n14.json')) if r['n']==14]
L1=cert(*lift([1,2,3,1,1,2,3,1])); L2=cert(*lift([1,1,2,3,1,1,2,3]))
for r in ext:
    c=cert(14,[tuple(e) for e in r['edges']]); print('matches lift(1,2,3,1):', c==L1, ' lift(1,1,2,3):', c==L2)
