# local columns at depth D: T-times and F-times of X0,X1,Z0,Z1; find interval weights w: compatible pairs sum<=0, columns sum>=1
import itertools,sys
D=5
def cols(D):
    S=set()
    for T in itertools.permutations(range(D),4):
        for F in itertools.permutations(range(D),4):
            if any(a==b for a,b in zip(T,F)): continue
            if all((T[x]<T[z])==(F[x]<F[z]) for x in(0,1) for z in (2,3)):
                S.add(tuple(tuple(sorted(p)) for p in zip(T,F)))
    return S
def main():
  for D in (4,5,6):
    C=cols(D); I=list(itertools.combinations(range(D),2)); print('D',D,'columns',len(C))
    comp=[(a,b) for a in I for b in I if len({*a,*b})==4 and max(a[0],b[0])<min(a[1],b[1])]
    print(' compat pairs',len(comp),comp[:12])
    rev=lambda i:(D-1-i[1],D-1-i[0])
    cls=[];ix={}
    for i in I:
        if i not in ix: ix[i]=ix[rev(i)]=len(cls);cls.append(i)
    ms={tuple(sorted(ix[i] for i in c)) for c in C}; cp={tuple(sorted((ix[a],ix[b]))) for a,b in comp}
    print(' classes',cls,'column types',len(ms))
    if D>5: continue
    R=range(-2,3) 
    ok=[]
    for w in itertools.product(R,repeat=len(cls)):
        if all(w[a]+w[b]<=0 for a,b in cp) and all(sum(w[i] for i in c)>=1 for c in ms): ok.append(w)
    print(' weights',len(ok),sorted(ok,key=lambda w:sum(map(abs,w)))[:5])
