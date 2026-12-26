import math
ANVIL_MAPS = [
    (3.923798038567, -6.095026865488, 3.905234618423),
    (3.278126713798, -3.328923386476, 0.989127286973),
    (3.505298394150, -5.137358782410, 1.968325560615),
    (2.815058591845, -3.685181239622, 1.417196497642),
    (2.245503932403, -2.443826979899, 0.963091710461),
    (2.256537145403, -2.166840097229, 0.929501253245),
]
def jacobi_eigvals(a, tol=1e-15, max_sweeps=100):
    n=len(a); m=[row[:] for row in a]
    for sweep in range(max_sweeps):
        off=sum(m[i][j]*m[i][j] for i in range(n) for j in range(n) if i!=j)
        if off<=tol*tol: break
        for p in range(n-1):
            for q in range(p+1,n):
                apq=m[p][q]
                if abs(apq)<1e-300: continue
                app,aqq=m[p][p],m[q][q]
                tau=(aqq-app)/(2*apq)
                t=(1 if tau>=0 else -1)/(abs(tau)+math.sqrt(1+tau*tau))
                c=1/math.sqrt(1+t*t); s=t*c
                for k in range(n):
                    if k==p or k==q: continue
                    mkp,mkq=m[k][p],m[k][q]
                    m[k][p]=m[p][k]=c*mkp-s*mkq
                    m[k][q]=m[q][k]=s*mkp+c*mkq
                m[p][p]=c*c*app-2*s*c*apq+s*s*aqq
                m[q][q]=s*s*app+2*s*c*apq+c*c*aqq
                m[p][q]=m[q][p]=0.0
    return sorted(m[i][i] for i in range(n))
def matmul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
def transpose(a): return [list(r) for r in zip(*a)]
def frob(a): return math.sqrt(sum(v*v for r in a for v in r))
def svals(a):
    g=matmul(transpose(a),a)
    ev=jacobi_eigvals(g)
    return sorted((math.sqrt(max(0.0,e)) for e in ev), reverse=True)
def cascade(x):
    n=1.05*frob(x)+1e-6
    x=[[v/n for v in r] for r in x]
    tall=len(x)>len(x[0])
    for a,b,c in ANVIL_MAPS:
        if tall:
            A=matmul(transpose(x),x)
        else:
            A=matmul(x,transpose(x))
        A2=matmul(A,A)
        B=[[b*A[i][j]+c*A2[i][j] for j in range(len(A))] for i in range(len(A))]
        if tall:
            x=[[a*x[i][j]+v for j,v in enumerate(matmul(x,B)[i])] for i in range(len(x))]
        else:
            x=[[a*x[i][j]+v for j,v in enumerate(matmul(B,x)[i])] for i in range(len(x))]
    return x
X=[[1.0,2.0,-0.5,0.3],[0.2,-1.0,0.7,1.1],[-0.9,0.4,0.1,-0.6],[0.5,0.3,-1.2,0.8],[0.1,-0.2,0.9,0.4],[0.7,0.6,0.2,-0.3]]
print('before', [f'{s:.6f}' for s in svals(X)])
Y=cascade(X)
print('after ', [f'{s:.6f}' for s in svals(Y)])
# rank-deficient
Z=[row[:] for row in X]; Z[5]=[Z[0][j]+Z[1][j] for j in range(4)]
print('rankdef before', [f'{s:.6f}' for s in svals(Z)])
print('rankdef after ', [f'{s:.6f}' for s in svals(cascade(Z))])
