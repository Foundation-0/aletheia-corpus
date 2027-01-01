"""Check Adams connectivity in CHAMP v1.6 generic and wall CM parts."""
import math
import re
import numpy as np
from checkold import groups, read, parse
p = 65521
assert all(p%d for d in range(2,math.isqrt(p)+1))


def vec(xs):
    return np.array(xs, dtype=np.int64)


def char_table(n, N):
    s = read(n, "Representations/CharacterData")
    labels = re.findall(r"phi_\{(\d+,\d+)\}('*)", s)
    assert len(labels) == N
    if n == 28:
        data = s.split('PowerSequence(IntegerRing())')[-1].split('Strings()')[0]
        X = vec(list(map(int, re.findall(r'-?\d+', data)))).reshape((N,N)) % p
        return X, X, labels
    m = int(re.search(r'CyclotomicField\((\d+)\)', s).group(1))
    z = next(a for a in range(1,p) if pow(a,m,p)==1
             and all(pow(a,k,p)!=1 for k in range(1,m) if m%k==0))
    coords = re.findall(r'RationalField\(\)\s*\|([^\]]*)\]',s)
    assert len(coords) == N*N and all(re.fullmatch(r"[-,0-9\s]+",a) for a in coords)
    T = vec([list(map(int,a.split(','))) for a in coords])
    def specialize(z):
        return (T @ vec([pow(z,i,p) for i in range(T.shape[1])])%p).reshape((N,N))
    return specialize(z),specialize(pow(z,-1,p)),labels


def exterior(n,T,Tbar,labels):
    r=2 if n<=15 else (4 if n==28 else 3)
    assert labels.count((f'{r},1',''))==1
    idx=labels.index((f'{r},1',''))
    U=Tbar[idx]
    if r==2:
        choices=[j for j,x in enumerate(Tbar) if x[0]==1 and np.all((x*T[idx]-U)%p==0)]
        assert len(choices)==1,(n,choices)
        return [U,Tbar[choices[0]]]
    # Each representative consisting of one generator is a reflection.
    source=read(n,"Representations/CharacterData").split('], [ PowerSequence(')[0]
    words=re.findall(r"\[([0-9, \n]+)\]",source)
    assert len(words)==len(U)-1
    refs=[i+1 for i,w in enumerate(words) if len(w.split(','))==1]
    choices=[j for j,x in enumerate(Tbar) if x[0]==1
             and np.all((x[refs]-U[refs]+r-1)%p==0)]
    assert len(choices)==1,(n,choices,refs)
    det=Tbar[choices[0]]
    prev=det*T[idx]%p
    if r==3:return [U,prev,det]
    # U tensor U has constituents of degrees 1,6,9, once each.
    assert n==28
    return [U,Tbar[labels.index(('6,6',"''"))],prev,det]


def build(n,N):
    T,Tbar,labels=char_table(n,N)
    order=int(T[:,0]@T[:,0])
    den=(T*Tbar).sum(axis=0)%p
    assert np.all(den>0) and np.all(order%den==0) and order<p
    sizes=order//den
    assert sum(sizes)==order
    assert np.all((T*sizes%p@Tbar.T-order*np.eye(N,dtype=np.int64))%p==0)
    ext=exterior(n,T,Tbar,labels)
    if n==28:
        multiplicities=(((ext[0]**2%p*sizes%p)@T.T)%p*pow(order,-1,p))%p
        assert sorted(T[multiplicities>0,0])==[1,6,9]
        assert sum(multiplicities)==3
        assert np.all(Tbar[(multiplicities==1)&(T[:,0]==6)][0]==ext[1])
    P=[]
    first=np.zeros((N,N),dtype=np.int64)
    for d in range(1,13):
        y=np.zeros(N,dtype=np.int64)
        for i,x in enumerate(ext[:d],1):
            y+=(-1)**(i-1)*x*(d if d==i else P[d-i-1])
        y%=p
        P.append(y)
        m=(T*(y*sizes%p)%p@Tbar.T)%p
        first[(first==0)&((m!=0)|(m.T!=0))]=d
    return first


def pieces(h):
    C=(h!=0)
    for i in range(len(C)):C|=C[:,i,None]&C[i,None,:]
    return C


def cmpart(first,part):
    part=vec(part)-1
    matrix=first[np.ix_(part,part)]
    for d in sorted(set(matrix.flatten())-{0}):
        if np.all(pieces((matrix!=0)&(matrix<=d))):
            return int(d)
    return None


for n in groups:
    c=read(n,"Cherednik/Gordon")
    names=re.findall(r'"(k\d+_\d+)"',c)
    N=int(re.search(r"RModule\(Integers\(\),\s*(\d+)\)",c).group(1))
    C=parse(c,r"Results\x60Data\[\{([^}]*)\}\]\x60CMFamilies",names,N)
    first=build(n,N)
    B=sorted({part for x in C.values() for part in x if len(part)>1})
    answers={b:cmpart(first,b) for b in B}
    bad=[b for b in B if answers[b] is None]
    assert not bad,(n,bad)
    print("G",n,"parts",len(B),"max",max(answers.values(),default=0))
print("All CM parts are connected.")
