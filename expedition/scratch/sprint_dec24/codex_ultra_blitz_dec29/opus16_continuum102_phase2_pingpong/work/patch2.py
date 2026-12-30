s=open('kn.py').read()
a=s.index("    def lapse("); b=s.index("    def rhs(I,d,Yv):")
s=s[:a]+'''    def lapse(I,Yv,iM2,src):
        """-(1/(M W)) (W N'/M)' + src N = 1, dense collocation; a stored inverse is refined until the residual is at rounding level"""
        dl=I.D['EE']@(Yv[1]-Yv[2]); h=I.cot+dl; pot=src/iM2; De=I.D['EE']; Do=I.D['OO']
        P=I.pre
        if P is not None and P[0] is I.Th:
            _,G,N=P; best=1e99; f=1/iM2
            for it in range(9):
                dN=De@N; r=f-(pot*N-Do@dN-h*dN); c=G@r; e=np.max(np.abs(c/N))
                N=N+c
                if e<1e-12: I.pre=(P[0],G,N); return N
                if e>.3*best or e>.5: 
                    if e<3e-11: I.pre=(P[0],G,N); return N
                    break
                best=e
        A=-(I.D2+h[:,None]*De); A[np.diag_indices(I.n)]+=pot
        G=np.linalg.inv(A); N=G@(1/iM2)
        for _ in range(2): dN=De@N; N=N+G@(1/iM2-(pot*N-Do@dN-h*dN))
        I.pre=(I.Th,G,N); I.ninv+=1
        return N
'''+s[b:]
s=s.replace("I.nrhs=0","I.nrhs=0").replace("I.Th=I.B.s.copy(); I.j=6*a","I.pre=None; I.ninv=0; I.Th=I.B.s.copy(); I.j=6*a")
open('kn.py','w').write(s)
e=open('evo.py').read()
e=e.replace("R.every=5","R.every=10").replace("if dev<1.25 and","if dev<1.3 and")
open('evo.py','w').write(e)
