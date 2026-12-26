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
    if s.Poly(s.gcd([E,*C]),x,y).total_degree()!=0:
        raise ValueError("common component")
    U=[s.resultant(E,g,y) for g in C]
    if 0 in U:
        raise ValueError("zero resultant")
    g=s.gcd(*U)
    factors=s.factor_list(g)[1]
    return [[int(s.degree(r,x)),int(m),str(r)] for r,m in factors]
if __name__=='__main__':
    import json
    for tri in [(25,9,16),(169,144,25),(225,169,196),(1,1,1),(5,5,4),(2,2,4),(17,2,25),(966290,290,1000000),(10001,10001,4),(10001,10001,40000)]:
        for a in [s.Rational(1,100),s.Rational(1,2),1,s.Rational(3,2),2,3,4,19,100,d-1]:
            row=solve(*tri,a+1)
            print(json.dumps(dict(squared=tri,alpha=str(a),gcd_factors=row),sort_keys=True),flush=True)
