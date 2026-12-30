"""Test code equivalences and the support-count invariant on the pinned comparison matrices."""
from pathlib import Path
from collections import Counter
import csv,json
ROOT=Path(__file__).resolve().parent/'results'

def check(b,msg):
    if not b:raise ValueError(msg)

def read(f):return json.loads(f.read_bytes())

def isomorphism(name,m,coord,u,v,w):
    recorded=read(ROOT/'frontier'/(name+'.json'))
    ours=read(ROOT/'codes'/(name+'.json'))
    def data(j):
        b,i=divmod(j,m)
        return m*(1-b)+(u*coord(i)+[v,w][b])%m
    check(sorted(map(data,range(2*m)))==list(range(2*m)),'data permutation')
    for side,shift in [('X',0),('Z',v+w)]:
        rows=recorded[side]
        check(len(rows)==m,'check range')
        for i,row in enumerate(rows):
            j=(u*coord(i)+shift)%m
            check(sorted(map(data,row))==ours['h'+side.lower()][j],'matrix relabeling')

def cardinality(X,Z):
    def shift(i):return i//63*63+(i+1)%63
    for H in [X,Z]:
        check(len(H)==63 and all(sorted(map(shift,row))==H[(i+1)%63] for i,row in enumerate(H)),'circulant')
    # A change of data block and inversion maps X to Z.
    check({tuple(sorted((1-j//63)*63+(-j)%63 for j in r)) for r in X}==set(map(tuple,Z)),'dual')
    def bits(r):return sum(1<<q for q in r)
    piv={}
    def residue(x):
        while x and x&-x in piv:x^=piv[x&-x]
        return x
    for r in X:
        v=residue(bits(r))
        if v:piv[v&-v]=v
    col=[sum(1<<i for i,r in enumerate(Z) if j in r) for j in range(126)]
    labels=[0]*126
    # Use a full linear quotient normal form.
    for j in range(126):
        t=1<<j
        for bit,b in sorted(piv.items()):
            if t&bit:t^=b
        labels[j]=t
    checks=list(map(bits,Z))
    pairs={}
    for i in range(126):
        for j in range(i):
            pairs.setdefault(col[i]^col[j],[]).append((i,j))
    found=set()
    def walk(s,x,y,free,b):
        if not s:
            if y:
                check(b==0,'shorter logical')
                sites=[i for i in range(126) if (x>>i)&1]
                for g in range(63):
                    found.add(bits(i//63*63+(i+g)%63 for i in sites))
            return
        if s.bit_count()>3*b:return
        if b==2:
            for i,j in pairs.get(s,[]):
                m=(1<<i)|(1<<j)
                if m&free==m:walk(0,x|m,y^labels[i]^labels[j],0,0)
            for i,h in enumerate(col):
                if h==s and free>>i&1:walk(0,x|(1<<i),y^labels[i],0,1)
            return
        chosen=checks[s.bit_length()-1]&free
        while chosen:
            i=chosen.bit_length()-1
            bit=1<<i
            chosen^=bit;free^=bit
            walk(s^col[i],x|bit,y^labels[i],free,b-1)
    for i in (0,63):walk(col[i],1<<i,labels[i],(1<<126)-(2<<i),9)
    counts=Counter((v&((1<<63)-1)).bit_count() for v in found)
    return [len(found)]+[counts[t] for t in range(11)]

def verify():
    isomorphism('180-4-14',90,lambda q:(81*(q//9)+10*(q%9))%90,-1,2,3)
    isomorphism('154-6-11',77,lambda q:q,54,2,0)
    c=read(ROOT/'codes/126-12-10.json');d=read(ROOT/'frontier/126-12-10.json')
    h=[cardinality(c['hx'],c['hz']),cardinality(d['X'],d['Z'])]
    with (ROOT/'sweep'/'supports126.csv').open(newline='') as fp:
        check([list(map(int,r[2:])) for r in list(csv.reader(fp))[1:]]==h,'weight spectra')
    return h[0][0],h[1][0]

if __name__=='__main__':print(verify())

def trace3(rows):
    # Sum over length-three closed walks on the integer Gram matrix.
    R=[set(r) for r in rows]
    gram=[{j:len(a&b) for j,b in enumerate(R) if a&b} for a in R]
    return sum(x*y*gram[k].get(i,0) for i,row in enumerate(gram)
               for j,x in row.items() for k,y in gram[j].items())

def catalogue():
    tables=read(ROOT/'frontier/groups90.json')
    def local(name):
        data=read(ROOT/'codes'/(name+'.json'))
        return trace3(data['hx']+data['hz'])
    values=[local('180-12-12'),local('180-12-12-b')]
    for g,a,b in [('5',(6,13),(11,62)),('6',(6,38),(23,72)),('7',(2,24),(27,40))]:
        op=tables[g]
        G=range(90)
        check(len(op)==90 and all(sorted(t)==list(G) for t in op),'group rows')
        check(all(op[0][i]==op[i][0]==i for i in G),'identity')
        check(all(op[op[i][j]][k]==op[i][op[j][k]] for i in G for j in G for k in G),'operation')
        X=[[i,i+90] for i in G]
        Z=[[i,i+90] for i in G]
        for i in G:
            for j in a:
                v=op[j-1][i]
                X[v].append(i)
                Z[i].append(v+90)
            for j in b:
                v=op[i][j-1]
                X[v].append(i+90)
                Z[i].append(v)
        check(all(len(set(r))==6 for r in X+Z),'catalogue rows')
        values.append(trace3(X+Z))
    check(values==[280800,286200,318600,278100,295920],'catalogue traces')
    comp=[local('168-4-14')]
    for label in ['168-4-14','168-4-14-b']:
        d=read(ROOT/'frontier'/(label+'.json'))
        comp.append(trace3(d['X']+d['Z']))
    return values,comp
