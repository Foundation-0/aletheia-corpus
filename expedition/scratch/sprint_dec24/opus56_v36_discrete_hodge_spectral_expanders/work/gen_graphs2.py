import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from la import *
J=lambda n:[[Q(1)]*n for _ in range(n)]
def sc(c,A): return [[Q(c)*x for x in r] for r in A]
def ldl(M):
    """M = sum D_k N_k^T N_k"""
    n=len(M); M=[r[:] for r in M]; D=[];N=[]
    for k in range(n):
        d=M[k][k]
        if d==0:
            assert all(x==0 for x in M[k]),('not psd',k); continue
        assert d>0
        row=[x/d for x in M[k]]
        L=1
        for x in row: L=lcm(L,x.denominator)
        ir=[x*L for x in row]
        D.append(d/(L*L)); N.append(ir)
        for i in range(n):
            for j in range(n): M[i][j]-=d*row[i]*row[j]
    return D,N
def sos(S,sig,a,c):
    n=len(S)
    M=add(add(sc(sig,S),sc(-sig*Q(a),I(n))),sc(c,J(n)))
    return ldl(M)
def adj(n,E):
    A=[[Q(0)]*n for _ in range(n)]
    for a,b in E: A[a][b]=A[b][a]=Q(1)
    return A
pet=adj(10,[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)])
cube=adj(8,[(i,i^b) for i in range(8) for b in (1,2,4)])
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
two=adj(8,[(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(4,7),(5,6),(5,7),(2,6),(3,7)])
one=adj(8,K4+[(a+4,b+4) for a,b in K4]+[(3,7)])
def lap(A): return [[(sum(A[i]) if i==j else 0)-A[i][j] for j in range(len(A))] for i in range(len(A))]
out=[];P=out.append
def cmd(name,G,stmt,S,sig,a,c,kind):
    D,N=sos(S,sig,a,c)
    P('theorem %s : %s :=\n  SosCert.%s (k := %d) (c := %s) (D := vec %s)\n    (N := %s) (by decide +kernel)\n'%(name,stmt,kind,len(D),c if Q(c).denominator==1 else '%d / %d'%(Q(c).numerator,Q(c).denominator),lv(D),lean(N)))
def eig(name,G,A,lam,doc):
    M=add(A,sc(-lam,I(len(A)))); k,B,C,K=cert(M)
    P('/-- Eigenvalue %s has multiplicity %d. -/\ntheorem %s : HasDim (fun x => mv %s.A x = (%s : Rat) * x) %d :=\n  eigenspace_dim (KernelCert.hasDim (M := shift %s.A (%s)) (k := %d) (B := %s)\n    (C := %s)\n    (K := %s) (by decide +kernel))\n'%(lam,k,name,G,lam,k,G,lam,k,lean(B),lean(C),lean(K)))
    return k
D0=__file__.rsplit('/',1)[0]
def part(n): return open(D0+'/part_%s.lean'%n).read()
def flush(n):
    open(sys.argv[1]+'/%s.lean'%n,'w').write('\n'.join(out)); out.clear()
P(part('tools')); flush('GraphTools')
P(part('fam')); flush('Families')
P(part('pet_h'))
P('/-! ## Generated certificates: Petersen graph -/\n')
cmd('petersen_lower','petersen','FormLower petersen.A (-2)',pet,1,-2,Q(1,10)*0,'lower')
cmd('petersen_upper','petersen','FormUpper petersen.A 1',pet,-1,1,Q(2,10),'upper')
print([eig('petersen_mult_%s'%n,'petersen',pet,l,'') for n,l in (('three',3),('one',1),('neg_two',-2))])
P(part('pet_t')); flush('Petersen'); P(part('cub_h'))
P('/-! ## Generated certificates: cube -/\n')
cmd('cube_gap','cube','FormLower cube.L 2',lap(cube),1,2,Q(2,8),'lower')
cmd('cube_lap_upper','cube','FormUpper cube.L 6',lap(cube),-1,6,0,'upper')
print([eig('cube_mult_%s'%n,'cube',cube,l,'') for n,l in (('three',3),('one',1),('neg_one',-1),('neg_three',-3))])
P(part('cub_t')); flush('Cube'); P(part('bot_h'))
P('/-! ## Generated certificates: joined cliques -/\n')
cmd('twoBridge_square','twoBridge','FormUpper (mm twoBridge.A twoBridge.A) 5',mul(two,two),-1,5,Q(4,8),'upper')
cmd('oneBridge_gap','oneBridge','FormLower oneBridge.L (7 / 20)',lap(one),1,Q(7,20),Q(7,160),'lower')
P(part('bot_t')); flush('Bottleneck')
# extra info
sg=[1 if bin(i).count('1')%2==0 else -1 for i in range(8)]
A2=mul(cube,cube)
print('cube sq',all(A2[i][j]==int(i==j)+1+sg[i]*sg[j] for i in range(8) for j in range(8)))
for nm,A in(('pet',pet),('cube',cube),('two',two),('one',one)):
    print(nm,[int(sum(r)) for r in A], 'min eig<=>nulls', {l:len(null(add(A,sc(-l,I(len(A)))),len(A))) for l in range(-4,5)})
import itertools
def cheeger(A):
    n=len(A);best=None
    for r in range(1,n//2+1):
        for S in itertools.combinations(range(n),r):
            b=sum(A[u][v] for u in S for v in range(n) if v not in S)
            c=(b/Q(r),b,S)
            if best is None or c<best: best=c
    return best
for nm,A in(('pet',pet),('cube',cube),('two',two),('one',one)): print(nm,cheeger(A))
