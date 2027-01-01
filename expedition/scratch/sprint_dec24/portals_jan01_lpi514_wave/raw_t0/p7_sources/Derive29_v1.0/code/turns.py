"""Two statements of Astra, checked anew.
1  Turns of four different axes: the sign changes diag(+-1) with determinant 1, lifted to Spin(4), form a group of 16 elements; the order of an element says after how many of its turns the loop comes undone.
2  The turns of charge 2 among the 45 of SO(10): their sum of products on the ten lines is (1 + iJ) on the coloured lines, up to a factor."""
import numpy as np, itertools
g=[]; s0=np.eye(2); sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1.,-1])
g=[np.kron(sx,s0),np.kron(sy,sx),np.kron(sy,sy),np.kron(sy,sz)]       # Clifford algebra of four directions
for i,j in itertools.product(range(4),repeat=2): assert np.allclose(g[i]@g[j]+g[j]@g[i],2*(i==j)*np.eye(4))
E=[np.eye(4,dtype=complex)]+[g[i]@g[j] for i in range(4) for j in range(i+1,4)]+[g[0]@g[1]@g[2]@g[3]]; G=[s*e for e in E for s in(1,-1)]
idx=lambda m:[k for k,x in enumerate(G) if np.allclose(x,m)]; assert all(len(idx(a@b))==1 for a in G for b in G)
def order(a):
    m=a; n=1
    while not np.allclose(m,np.eye(4)): m=m@a; n+=1
    return n
O=[order(a) for a in G]; print('1 group of %d elements, closed ; orders '%len(G),{n:O.count(n) for n in sorted(set(O))},'; so 96 equal turns or half turns come undone:',all(96%n==0 for n in O))
J=np.zeros((10,10))
for i in range(3): J[2*i,2*i+1]=-1; J[2*i+1,2*i]=1
T=[]
for a in range(10):
    for b in range(a+1,10): t=np.zeros((10,10)); t[a,b]=1; t[b,a]=-1; T.append(t)
A=np.array([[np.trace(t.T@(J@u-u@J))/2 for u in T] for t in T]); w,U=np.linalg.eig(A); q=np.round((w/1j).real).astype(int); print('2 charges of the 45 turns under J:',{k:int((q==k).sum()) for k in sorted(set(q))})
V=np.array([U[:,k] for k in np.where(q==2)[0]]); Qm,_=np.linalg.qr(V.T); S=sum(M@M.conj().T for M in(sum(c*t for c,t in zip(Qm[:,k],T)) for k in range(Qm.shape[1]))); PC=-J@J
for s in(1,-1): W=PC+s*1j*J; f=np.trace(S@W.conj().T).real/np.trace(W@W.conj().T).real; print('   sum over charge +2 against %.3f (1 %+d iJ): %.1e'%(f,s,abs(S-f*W).max()))
