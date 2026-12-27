import sys; sys.path.insert(0,'.')
import yosys_verify_zeroskip as Y, json
Y.ACK=1
nl=json.load(open('netlists/di_zeroskip_mac8.json')); c=Y.Core(nl)
t,g,p=Y.acknowledgement(c)
name={}
for pn,(d,b) in nl['ports'].items():
    for i,x in enumerate(b): name.setdefault(x,'%s[%d]'%(pn,i))
sigs=[b for pn,(d,bits) in nl['ports'].items() if d=='input' for b in bits]+[y for _,_,y in nl['cells']]
env=set(nl['ports']['acc_req'][1])|{c.done}
sigs=[b for b in sigs if b not in env]
want=[k for r in (range(24,48),range(216,240),range(264,288)) for k in r]
gs=[x for x in g if x[0]=='indication.acknowledge' and int(x[1][4:]) in want]
bad=[]
with Y.ThreadPoolExecutor(12) as P:
    parts=[gs[i::12] for i in range(12)]
    for part,res in zip(parts,P.map(lambda q:Y.sat_run('\n'.join(t[x[1]] for x in q),q),parts)):
        bad+=[x[1] for x,r in zip(part,res) if not r[1]]
for m in sorted(bad,key=lambda s:int(s[4:])):
    b=sigs[int(m[4:])]
    print(m,b,name.get(b),[ (i,cc) for i,cc in enumerate(nl['cells']) if cc[2]==b or b in cc[1]], [gr for gr in nl['groups'] if b in gr[0]])
