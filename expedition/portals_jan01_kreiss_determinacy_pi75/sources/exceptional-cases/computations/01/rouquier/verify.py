"""Exact replay of the Rouquier to Adams comparison for ST 16--22.
With one argument, regenerate the two compact input tables from CHAMP v1.6.
No Magma, external Python dependencies, or network calls.
"""
import bz2, hashlib, itertools, math, re, sys, zipfile
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

GROUPS = {16:10,17:20,18:30,19:60,20:6,21:12,22:4}
ORDERS = {16:[5,5],17:[2,5],18:[3,5],19:[2,3,5],20:[3,3],21:[2,3],22:[2,2,2]}
NAMES = ('1','2','3','4s','5','6','2g','3g','4')
ANGLES = ((0,1),(30,1),(15,30),(10,20),(20,20),(6,12),(12,12),(18,12),(24,12))
DB_HASH = '218e2b77127f8a6427f1994c300b40a055a6f5abe60e47c213e4cba7b74a4eda'

# Integer coordinate vectors in Z[zeta_60] in the power basis.
Z = []
v = [1]+[0]*15
for _ in range(60):
    Z.append(tuple(v))
    v = [0]+v
    leading = v.pop()
    for power,coef in ((14,1),(10,-1),(8,-1),(6,-1),(2,1),(0,1)):
        v[power] -= coef*leading
assert tuple(v)==Z[0] and len(set(Z))==60

def value(powers):
    return tuple(map(sum,zip(*(Z[p%60] for p in powers))))

def weights(b):
    if b=='4':
        return (8,6,-6,-8)
    j=int(b[0])-1
    return tuple((j-2*i)*(7 if b.endswith('g') else 1) for i in range(j+1))

def standard(L):
    return [(b,k) for b in NAMES for k in range(weights(b)[0]%2,L,2)]

def multiplicities(b,k,t):
    w=weights(b)
    assert all((k+a)%2==0 for a in w)
    c=Counter(((k+a)//2)%t for a in w)
    return tuple(c[j] for j in range(t))

def euler(label,orders):
    b,k=label
    return tuple((60//len(weights(b)))*v for t in orders for v in multiplicities(b,k,t))

def prim(v):
    if not any(v):
        return ()
    g=math.gcd(*v)
    if next(x for x in v if x)<0:
        g=-g
    return tuple(x//g for x in v)

def diff(v,w):
    return prim([x-y for x,y in zip(v,w)])

@lru_cache(None)
def inner(a,b,d):
    # The irreducible binary characters are real. Expand their product
    # against the two eigenvalues of Psi^d on the natural representation.
    total=[0]*16
    for t,n in ANGLES:
        for i,j,k in itertools.product(weights(a),weights(b),(d,-d)):
            root=Z[((i+j+k)*t)%60]
            for r,c in enumerate(root):
                total[r]+=n*c
    assert not any(total[1:]) and total[0]%120==0
    return total[0]//120

@lru_cache(None)
def link(L,A,B):
    a,k=A
    b,l=B
    for d in range((k-l)%L or L,61,L):
        t=inner(a,b,d)
        if t:
            return d,t
    return None

def char_map(raw,i):
    """Match all table entries. The defining character is phi_{2,1}."""
    L=GROUPS[i]
    n=len(standard(L))
    C=int(re.search(r'PowerSequence\(CyclotomicField\((\d+)\)',raw)[1])
    assert 60%C==0
    basis=[Z[j*(60//C)] for j in range(sum(math.gcd(k,C)==1 for k in range(C)))]
    vals=re.findall(r'RationalField\(\) \|\s*([^]]+)\]',raw)
    words=[[]]+[list(map(int,q.split(','))) for q in
                re.findall(r'\\\[([^]]+)\]',raw.split('PowerSequence(CyclotomicField')[0])]
    assert len(vals)==n*n and len(words)==n
    @lru_cache(None)
    def read(v):
        parts=list(map(int,v.split(',')))
        assert len(parts)==len(basis)
        return tuple(sum(x*y for x,y in zip(parts,c)) for c in zip(*basis))
    rows=[tuple(map(read,vals[t:t+n])) for t in range(0,n*n,n)]
    names=re.findall(r'phi_\{([^"]+)',raw.split('[ Strings()')[-1])
    assert len(names)==n and names.count('2,1}')==1
    nat=rows[names.index('2,1}')]
    possibilities={}
    for r in range(0,60,60//L):
        for a,nc in ANGLES:
            key=((2*r)%60,value((r+a,r-a)))
            possibilities[key]=(r,a)
    split=[]
    for w,tr in zip(words,nat):
        det=sum(60//ORDERS[i][t-1] for t in w)%60
        if len(w)==1:
            assert tr==value((0,det))
        split.append(possibilities[det,tr])
    lookup={tuple(value(k*r+m*a for m in weights(b)) for r,a in split):(b,k)
            for b,k in standard(L)}
    out=[lookup[row] for row in rows]
    assert set(out)==set(standard(L))
    return out

def datafile(db,i,part):
    opts=['Champ-DB/ReflectionGroups/G%d_CHEVIE/%s.o.m%s'%(i,part,end)
          for end in ('','.bz2')]
    which,=[s for s in opts if s in db.namelist()]
    raw=db.read(which)
    return (bz2.decompress(raw) if which.endswith('.bz2') else raw).decode()

def parse_rouquier(raw,orders,n):
    """The CHAMP variables are x[b,j]-x[b,0], for j=1,...,b-1."""
    names=re.search(r'AssignNames\(~P,\[(.*?)\]\);',raw)[1]
    assert names==','.join('"k_{%d,%d}"'%(t,j) for t,b in enumerate(orders,1)
                           for j in range(1,b))
    records=re.findall(r'res\[(.*?)\]\s*:=\s*\{(.*?)\};',raw,re.S)
    assert len(records)==raw.count('res[')
    table={}
    for key,s in records:
        blocks=[tuple(sorted(map(int,q.split(',')))) for q in re.findall(r'\{([^{}]*)\}',s)]
        assert sorted(itertools.chain(*blocks))==list(range(1,n+1))
        if key=='1':
            h=()
        else:
            co=[0]*sum(b-1 for b in orders)
            expr=key.replace(' ','').replace('\n','')
            parts=re.findall(r'([+-]?)(\d+\*)?P\.(\d+)',expr)
            assert ''.join(a+c+'P.'+d for a,c,d in parts)==expr
            for sign,c,j in parts:
                co[int(j)-1]+=(-1 if sign=='-' else 1)*int(c[:-1] or '1')
            full=[]
            for b in orders:
                row=co[:b-1]
                co=co[b-1:]
                full.extend([-sum(row)]+row)
            h=prim(full)
            assert h
        assert h not in table
        table[h]=sorted(blocks)
    return table

def compact(dbfile):
    h=hashlib.sha256()
    with open(dbfile,'rb') as stream:
        for chunk in iter(lambda:stream.read(1024*1024),b''):
            h.update(chunk)
    if h.hexdigest()!=DB_HASH:
        # For the compact distribution compare each uncompressed member.
        entries=(Path(__file__).resolve().parents[1]/"runs"/"champ.log").read_text().splitlines()
        expected={name:digest for digest,name in (line.split() for line in entries)}
        with zipfile.ZipFile(dbfile) as subset:
            assert len(expected)==68 and set(subset.namelist())==set(expected)
            for name,digest in expected.items():
                assert hashlib.sha256(subset.read(name)).hexdigest()==digest
    chars=['ST\tCHAMP_index\tI_type\tcentral_exponent']
    tables=['ST\tprimitive_normal_in_x\tmerged_generic_representatives']
    with zipfile.ZipFile(dbfile) as db:
        for i in GROUPS:
            orders=sorted(set(ORDERS[i]))
            M=char_map(datafile(db,i,'Representations/CharacterData'),i)
            chars.extend('%d\t%d\t%s\t%d'%(i,j,b,k) for j,(b,k) in enumerate(M,1))
            T=parse_rouquier(datafile(db,i,'Hecke/RouquierFamilies'),orders,len(M))
            leaders={x:block[0] for block in T[()] for x in block}
            for h,blocks in sorted(T.items()):
                merges=[]
                for B in blocks:
                    ids=[x for x in B if not h or leaders[x]==x]
                    assert not h or sorted(x for x in leaders if leaders[x] in ids)==list(B)
                    if len(ids)>1:
                        merges.append(','.join(map(str,ids)))
                tables.append('%d\t%s\t%s'%(i,','.join(map(str,h)) or 'generic',
                                             ' '.join(merges) or '-'))
    return '\n'.join(chars)+'\n','\n'.join(tables)+'\n'

def load_files():
    chars=defaultdict(list)
    tables=defaultdict(dict)
    for line in Path('characters.tsv').read_text().splitlines()[1:]:
        i,j,b,k=line.split('\t')
        assert int(j)==len(chars[int(i)])+1
        chars[int(i)].append((b,int(k)))
    for line in Path('walls.tsv').read_text().splitlines()[1:]:
        i,h,merges=line.split('\t')
        H=() if h=='generic' else tuple(map(int,h.split(',')))
        assert H not in tables[int(i)]
        tables[int(i)][H]=[list(map(int,B.split(','))) for B in merges.split() if B!='-']
    return chars,tables

def expand(universe,merges):
    chosen=set(itertools.chain(*merges))
    assert len(chosen)==sum(map(len,merges)) and chosen<=set(universe)
    return sorted(merges+[[i] for i in universe if i not in chosen])

def check_group(i,M,T):
    L=GROUPS[i]
    orders=sorted(set(ORDERS[i]))
    assert sorted(M)==sorted(standard(L))
    assert len(T)==dict(zip(GROUPS,(81,147,274,445,13,38,1)))[i]
    generic={B[0]:B for B in expand(range(1,len(M)+1),T[()])}
    E=[euler(x,orders) for x in M]
    assert len(generic)==len(set(E))
    blocks=pairs=no_direct=0
    reversed_bad=0
    for h,row in sorted(T.items()):
        if h:
            assert len(h)==sum(orders) and h==prim(h)
            revidx=[]
            start=0
            for b in orders:
                assert not sum(h[start:start+b])
                revidx.extend(h[start+(-j)%b] for j in range(b))
                start+=b
            rev=prim(revidx)
            partition=[sorted(x for t in merge for x in generic[t])
                       for merge in expand(generic,row)]
        else:
            rev=()
            partition=list(generic.values())
        bad=False
        for block in partition:
            blocks+=1
            G={x:{x} for x in block}
            for x,y in itertools.combinations(block,2):
                pairs+=1
                h0=diff(E[x-1],E[y-1])
                assert h0==() or h0==h
                bad|=bool(h0 and h0!=rev)
                a=link(L,M[x-1],M[y-1])
                if not a:
                    no_direct+=1
                    continue
                s=G[x]|G[y]
                for z in s:
                    G[z]=s
            assert len(G[block[0]])==len(block)
        reversed_bad+=bad
    print(i,len(M),M.index(('2',1))+1,len(generic),len(T)-1,blocks,pairs,no_direct,reversed_bad)

def norm_test():
    E={x:euler(x,(2,3,5)) for x in standard(60)}
    valid={1,3,7,13,19,21,31}
    count=Counter()
    for A,B in itertools.combinations(E,2):
        h=diff(E[A],E[B])
        norm=sum(x*x for x in h)//2
        a,k=A
        b,l=B
        d=(k-l)%60 or 60
        v=inner(a,b,d)
        mn=len(weights(a))*len(weights(b))
        g=sum(x*y for x,y in zip(E[A],E[B]))
        assert v*3600==mn*(g-3600)
        if not h or (norm in valid and (norm!=13 or h[0]==2)):
            assert v!=0
            count[norm]+=1
    print('G19 distinct pairs by half squared norm (0 = generic):',sorted(count.items()))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('This checker requires assertions.')
    if len(sys.argv)>1:
        regenerated=compact(sys.argv[1])
        for filename,data in zip(('characters.tsv','walls.tsv'),regenerated):
            if Path(filename).exists():
                assert Path(filename).read_text()==data
            else:
                Path(filename).write_text(data)
    C,T=load_files()
    print('ST labels V_index generic_blocks walls blocks pairs need_path reversed_bad_walls')
    for i in GROUPS:
        check_group(i,C[i],T[i])
    norm_test()
    print('Checks passed.')
