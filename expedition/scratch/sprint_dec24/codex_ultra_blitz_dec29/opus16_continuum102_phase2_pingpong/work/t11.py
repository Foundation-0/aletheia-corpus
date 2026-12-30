from t9 import *
for f in sys.argv[1:]:
    I,Y,d=load(f); E,K,_=I.clock(d); v,L,m,A,Yy,Z,vn,Ln,a,y,b=Y; r=I.rhs(d,Y); 
    # value at the pole itself
    P=I.B.at('EE',np.zeros(1)); at0=lambda x:(P@x)[0]
    print(f,'cone m-v/2 at pole',at0(m-v/2),' shear (K-Ln)-vn/2 over K:',at0(K-Ln-vn/2)/K,'cond',)
    np.set_printoptions(precision=7,linewidth=170)
    print(' vn/K',(vn/K)[:8]); print(' Ln/K',(Ln/K)[:8]); print(' dvn ',r[6][:8]/K); print(' dLn ',r[7][:8]/K); print(' m-v/2',(m-v/2)[:8]); print(' th',I.Th[:8])
