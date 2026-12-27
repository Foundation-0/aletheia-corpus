import sys,json
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
for t,A,B in (('di_cca16',0xda,0x26),('di_cca8',0x58,0x6e)):
    nl=json.load(open('netlists/'+t+'.json')); c=v.Core(nl,['a','b']); D=c.nx//8
    X=[int((A>>(2*(i//4)))&3==i%4) for i in range(4*D)]+[int((B>>(2*(i//4)))&3==i%4) for i in range(4*D)]
    val={}
    def g(b):
        if isinstance(b,str): return int(b=='1')
        k,i=c.src[b]
        if k=='x': return X[i]
        if i not in val:
            ty,p=c.gates[i]; a=[g(q) for q in p]
            val[i]=a[0]&a[1] if ty=='c2' else v.GATE[ty](*a)
        return val[i]
    S=[g(b) for b in c.ports['s']]; got=[[j for j in range(4) if S[4*i+j]] for i in range(D)]
    print(t,got,'cout',[g(b) for b in c.ports['cout']],'done',g(c.ports['done'][0]),'ref',[(A+B)>>(2*i)&3 for i in range(D)],[ (ty,p) for ty,p in c.gates if any(isinstance(q,str) for q in p)][:5])
