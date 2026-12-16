import sympy as s
x,y,d = s.symbols('x y d')
l = x,y,1-x-y
def solve(a,b,c,t):
    J=a*y*l[2]+b*x*l[2]+c*x*y
    A = (2*a*b+2*b*c+2*c*a-a*a-b*b-c*c)/4 if isinstance(a,s.Expr) else s.Rational(2*a*b+2*b*c+2*c*a-a*a-b*b-c*c,4)
    R = [c*y+b*l[2]-J,c*x+a*l[2]-J,b*x+a*y-J]
    P=s.prod(R)
    E=s.expand(4*t*t*A*x*y*l[2]*J-(2*t-1)*P)
    def L(i,j,z):
        return s.expand(R[i]*R[j]*(s.diff(l[i],z)*l[j]-s.diff(l[j],z)*l[i])+t*l[i]*l[j]*(s.diff(R[i],z)*R[j]-s.diff(R[j],z)*R[i]))
    C=[s.expand(E.diff(y)*L(i,2,x)-E.diff(x)*L(i,2,y)) for i in range(2)]
    print('gcd',s.gcd([E,*C]))
    U=[s.resultant(E,g,y) for g in C]
    gcd=s.gcd(*U)
    print('degrees', [s.degree(r,x) for r in U])
    print('factors', [(s.degree(r,x),m,str(r)[:100]) for r,m in s.factor_list(gcd)[1]])
    return E,C
if __name__=='__main__':
    for tri in [(25,9,16),(5,5,4),(1,1,1),(169,225,196)]:
        solve(*tri,2)
    solve(5,5,4,d)
