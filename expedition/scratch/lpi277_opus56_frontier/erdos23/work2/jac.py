import math
def eigh(A):
    n=len(A);A=[r[:] for r in A];V=[[float(i==j) for j in range(n)] for i in range(n)]
    for _ in range(60):
        off=max((abs(A[i][j]) for i in range(n) for j in range(i)),default=0)
        if off<1e-15:break
        for p in range(n):
            for q in range(p+1,n):
                if abs(A[p][q])<1e-18: continue
                th=(A[q][q]-A[p][p])/(2*A[p][q]);t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1));c=1/math.sqrt(t*t+1);s=t*c
                for k in range(n): x,y=A[k][p],A[k][q];A[k][p]=c*x-s*y;A[k][q]=s*x+c*y
                for k in range(n): x,y=A[p][k],A[q][k];A[p][k]=c*x-s*y;A[q][k]=s*x+c*y
                for k in range(n): x,y=V[k][p],V[k][q];V[k][p]=c*x-s*y;V[k][q]=s*x+c*y
    o=sorted(range(n),key=lambda i:A[i][i]);return [A[i][i] for i in o],[[V[k][i] for k in range(n)] for i in o]
