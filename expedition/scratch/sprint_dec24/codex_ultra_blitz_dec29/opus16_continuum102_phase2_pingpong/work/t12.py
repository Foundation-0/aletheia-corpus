from t9 import *
f,n=sys.argv[1],int(sys.argv[2]); I0,Y0,d=load(f); B0=I0.B; B=Basis(n)
I=Interior(24,I0.a0,I0.Q,I0.Ec); I.n=n; I.B=B; I.pre=None; I.j=I0.j; I.setmap(B.s+B0.at('OO',B.s)@(I0.Th-B0.s)); Y=np.array([B0.at(PAR[k],B.s)@Y0[i] for i,k in enumerate(FIELDS)])
jac=-d*math.pi/I.w; sc=scales(I,Y); use=[j for j in range(12) if abs(Y[j]).max()>0]; r0=I.rhs(d,Y)
cap=1.8/((I.N*np.exp(-Y[2])/I.Ts).max()*jac*2*n)
J=np.zeros((len(use)*n,len(use)*n)); eps=1e-6
for a,j in enumerate(use):
    for i in range(n):
        Yp=Y.copy(); Yp[j,i]+=eps*sc[j,0]; Ym=Y.copy(); Ym[j,i]-=eps*sc[j,0]
        J[:,a*n+i]=((I.rhs(d,Yp)-I.rhs(d,Ym))/(2*eps)/sc*jac)[use].ravel()
w,V=np.linalg.eig(J); print(f,'d',d,'1.8/cap(max wave freq)=%.3g'%(1.8/cap))
for key,lab in ((-w.real,'most growing'),(w.real,'most decaying'),(-abs(w.imag),'fastest')):
    for i in np.argsort(key)[:4]:
        u=abs(V[:,i]).reshape(len(use),n); fj=u.max(1).argmax(); print(lab,'%.3g%+.3gi'%(w[i].real,w[i].imag),'field',FIELDS[use[fj]],'at node',u[fj].argmax(),'th=%.3g'%I.Th[u[fj].argmax()])
i=np.argmax(w.real); u=V[:,i].reshape(len(use),n); u=u/u.flat[abs(u).argmax()]
for a,j in enumerate(use): print(FIELDS[j],'scale %.1e'%sc[j,0],np.array2string(u[a,:7].real,precision=3))
r=J@V[:,i]
# block contributions to the growth: row field <- column field
print('blocks'); 
for a,j in enumerate(use):
    row=[(FIELDS[k],abs((J[a*n:(a+1)*n,b*n:(b+1)*n]@V[b*n:(b+1)*n,i])).max()) for b,k in enumerate(use)]; row.sort(key=lambda t:-t[1]); print(FIELDS[j],'<-',' '.join('%s %.1e'%t for t in row[:4]))
