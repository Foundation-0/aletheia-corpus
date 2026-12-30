"""Exact GL2 changes in the pairs with common output direction."""
from rational import *
def basis_pairs(pair):
    (r,a,b,c),(s,u,v,w)=pair
    if c!=w:raise ArithmeticError('unequal outputs')
    i,j=next((i,j) for i,j in combinations(range(len(a)),2) if a[i]*u[j]!=a[j]*u[i])
    # Enumerate projective directions by their entries at i,j.
    lines=set()
    for p,q in product(range(-6,7),repeat=2):
        g,(h,k)=primitive((p*u[j]-q*u[i],q*a[i]-p*a[j]))
        if g:lines.add((h,k))
    for (h,k),(l,m) in combinations(sorted(lines),2):
        det=h*m-l*k
        def make(h,k,m,l):
            g,A=primitive(tuple(h*x+k*y for x,y in zip(a,u)))
            den=lcm(r.denominator,s.denominator)
            B=tuple(int(den*r)*m*x-int(den*s)*l*y for x,y in zip(b,v))
            return term(Q(g,det*den),A,B,c)
        yield [make(h,k,m,l),make(l,m,-k,-h)]
def cost(L):
    z=export(L)
    return (sum(d for d,*_ in z),sum(abs(x)+int(x!=0)*4 for _,*row in z for a in row for x in a))
def shrink(L):
    B=raw(L)
    groups=defaultdict(list)
    for j,r in enumerate(B):groups[r[3]].append(j)
    for ixs in groups.values():
        if len(ixs)==2:
            i,j=ixs
            pair=[B[i],B[j]]
            P=min(basis_pairs(pair),key=cost)
            compare(P,pair)
            B[i],B[j]=P
    compare(B,raw(L))
    return export(B)
if __name__=='__main__':
    for f in ['M24','G20','F20']:
        B=shrink(json.load(open(f+'.json')))
        print(f,cost(raw(B)),Counter(row[0] for row in B))
        json.dump(B,open(f+'b.json','w'))
