from evo import *
def load(f):
    z=np.load(f); Q,a,Ec=z['p']; Y=z['Y']; n=Y.shape[1]; I=Interior(24,a,Q,Ec); I.n=n; I.B=Basis(n); I.pre=None; I.j=float(z['j']); I.setmap(z['Th'])

    return I,Y,float(z['d'])
if __name__=="__main__":
    I,Y,d=load(sys.argv[1]); n=I.n; I.rhs(d,Y); N=I.N; h,hs,mo,ms,_=I.constraints(d,Y)
    E,K,sh,fA,fY,g,iX,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y)
    sp=N*np.exp(-Y[2])/I.Ts*(-d)*math.pi/I.w*2*n/1.8     # steps per e-fold of d
    M=np.exp(Y[2]); prop=np.cumsum(M*I.Ts)*math.pi/2/n
    print('d',d,'K',K,'E',E)
    for i in list(range(0,40,4))+list(range(40,n,(n-40)//26)):
        print('%3d th=%.4f prop=%.3g circ=%.3g N=%.3g steps/ef=%.0f v=%.2f L=%.2f m=%.2f vn/K=%.3g Ln/K=%.3g ts=%.1e tn=%.1e sig=%.2e h=%.0e mo=%.0e'%(i,I.Th[i],prop[i],np.exp(Y[0][i]/2)*I.sn[i],N[i],sp[i],Y[0][i],Y[1][i],Y[2][i],Y[6][i]/K,Y[7][i]/K,t_s[i],t_n[i],sig[i],h[i]/hs[i],mo[i]/hs[i]))
    for j,kk in enumerate(FIELDS):
        co=abs(I.B.I[PAR[kk]]@Y[j]); 
        if co.max()>0: print(kk,' '.join('%.0e'%(co[i:i+n//12].max()/co.max()) for i in range(0,n,n//12)))
