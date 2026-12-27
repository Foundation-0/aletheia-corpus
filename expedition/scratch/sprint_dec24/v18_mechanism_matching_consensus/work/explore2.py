import importlib.util
sp=importlib.util.spec_from_file_location("ck","mechanism_consensus_cert_checker.py");CK=importlib.util.module_from_spec(sp);sp.loader.exec_module(CK)
def split_brain(n,f,block):
    """messages of block c in the three scenarios"""
    wire=lambda i,c,j: (not c) if {block[i],block[j]}=={0,1} else c
    nodes={(i,c):(c,None,False) for i in range(n) for c in (False,True)}
    tables=[]
    R=3*(f+1)
    hist=[]
    for t in range(R):
        hist.append(dict(nodes))
        nodes={(i,c):CK.king_receive(n,f,t,nodes[i,c],[CK.king_send(t,nodes[j,wire(i,c,j)]) for j in range(n)]) for i in range(n) for c in (False,True)}
    out=[]
    # scenario: faulty block b, copy per block
    for b,copy in ((0,(False,False,False)),(1,(True,True,True)),(2,(True,False,False)),(2,(False,True,True))):
        cp=[copy[block[i]] for i in range(n)]
        msgs=[[[CK.king_send(t,hist[t][j,wire(i,cp[i],j)]) if block[j]==b else None for i in range(n)] for j in range(n)] for t in range(R)]
        L={i for i in range(n) if block[i]==b}
        vals=CK.king_run(n,f,L,cp,msgs)
        out.append((b,copy,[ (i,vals[i]) for i in range(n) if i not in L],cp,msgs))
    return out
for n,f,bl in ((3,1,[0,1,2]),(6,2,[0,0,1,1,2,2]),(6,2,[2,2,0,0,1,1])):
    for perm in __import__('itertools').permutations(range(3)):
        for o in split_brain(n,f,[perm[b] for b in bl]): print(n,perm,o[:3],o[3])
