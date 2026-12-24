from sympy import symbols,prod,factor,Poly
x,y,z=symbols('x y z')
t=1+z
B=1+y
p=4+3*y
H=(-p,y*(x-1),p*x)
a=x*y
N=[a*p*p+B*H[i-1]*H[i-2] for i in range(3)]
W=[B*(H[i]-H[i-1])*(H[i]-H[i-2]) for i in range(3)]
G=[[(1-t)*B*H[i]*H[j]*prod(N) + t*a*p*p*((W[i]*N[i-1]*N[i-2] if i==j else 0)-prod(N)) for j in range(3)] for i in range(3)]
for v in N: print(factor(v))
for i in range(3):
    print(factor(G[i][i]))
    print(factor(G[i][i]*(G[i-1][i-1]+G[i-2][i-2]-2*G[i-1][i-2])))
