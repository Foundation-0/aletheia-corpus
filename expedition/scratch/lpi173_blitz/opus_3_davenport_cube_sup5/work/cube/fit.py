from fractions import Fraction as F
exec(open('fam.py').read().split('C=lambda')[0])
def polyfit(xs,ys,deg=3):
    # solve Vandermonde exactly
    n=deg+1; A=[[F(x)**j for j in range(n)]+[F(y)] for x,y in zip(xs[:n],ys[:n])]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        for r in range(n):
            if r!=c:
                f=A[r][c]/A[c][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    co=[A[i][n]/A[i][i] for i in range(n)]
    for x,y in zip(xs,ys):
        if sum(co[j]*x**j for j in range(n))!=y: return None
    return co
for name,f,ms in [('odd',odd,list(range(3,30,2))),('even',even,list(range(2,30,2)))]:
    Ds=[cof(f(m)) for m in ms]
    for i in range(4):
        print(name,i,polyfit(ms,[D[i] for D in Ds]))
