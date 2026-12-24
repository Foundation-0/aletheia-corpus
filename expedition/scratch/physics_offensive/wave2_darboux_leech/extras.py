"""Mutation and cross-checks of the two standalone executables."""
import os, io, ast, contextlib
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from math import comb
p, c = [Path(os.environ[x]) / 'verify.py' for x in ('D', 'L')]
def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def load(path, a='', b=''):
    s=path.read_text()
    if a:
        require(s.count(a)==1, a)
        s=s.replace(a,b)
    d={'__name__':'test'}
    exec(compile(s,'verify.py','exec'),d)
    return d

def mutate(path, changes):
    for a,b in changes:
        f=load(path,a,b)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                f['main']()
        except ValueError as ex:
            print('REJECT',a,b,ex)
        else:
            raise RuntimeError(a)

for path in (p,c):
    tree=ast.parse(path.read_text())
    require(not any(isinstance(t,ast.Assert) or (isinstance(t,ast.Constant) and isinstance(t.value,(complex,float))) or (isinstance(t,ast.Name) and t.id in ('float','complex')) for t in ast.walk(tree)),path)
mutate(p,[('3*m*b*h\n    beta_num','4*m*b*h\n    beta_num'),
          ('ell*(ell+1)*r-6*m','ell*(ell+1)*r-5*m'),
          ('9*lam*m**2*r','8*lam*m**2*r'),
          ('Q(1, 16)','Q(1, 15)'),
          ('return h*(num.dr()', 'return r*(num.dr()'),
          ('a-b*z, a+b*z','a+b*z, a+b*z'),
          ('p, q = q, p+2*q','p, q = q, 2*p+2*q'),
          ('i//2 != j//2','i != j'),
          ('s*E**delta*t**4','s*E**delta*t**3'),
          ('Q(1, 100)*3','Q(0)*3')])
mutate(c,[('0xAE3','0xAE2'),
          ('16-4*(minus+minus % 2)','16-4*minus'),
          ('23**2 < 4*140','24**2 < 4*140'),
          ('(-k*k, 1)','(-k, 1)'),
          ('ratio = six[2]/six[1]','ratio = six[1]/six[0]'),
          ('s = Q(8, 3)','s = Q(7, 3)'),
          ('traces = [(2,), (-2, 1)]','traces = [(2,), (-1, 1)]'),
          ('1 if d <= 2 else 2','1 if d <= 2 else 1'),
          ('Q(-1, 4)','Q(-1, 2)'),
          ('entry = lap[a][b]-','entry = lap[a][b]+')])
# Independently count weighted exit sums by partitioning the complete
# subgraph into the root component, its closed boundary and free exterior.
f=load(p)
edges=f['EDGES']
def induced(mask):
    return sum(mask>>i&1 and mask>>j&1 for i,j in edges)
connected={}
out=[0]*13
for mask in range(1,64,2):
    a=induced(mask)
    row=[comb(a,i) for i in range(a+1)]
    for sub,conn in connected.items():
        if sub&mask != sub: continue
        b=induced(mask^sub)
        for j,x in enumerate(conn):
            for k in range(b+1):
                row[j+k]-=x*comb(b,k)
    connected[mask]=row
    b=induced(63^mask)
    for j,x in enumerate(row):
        for k in range(b+1):out[j+k]+=x*(mask.bit_count()-1)*comb(b,k)
require(out==f['cell']('bond'),out)
print('independent root-component recurrence',out)
# Independent exact numerical spectral checks via logarithmic differentiation
for m,l,r in product([Q(1,3),Q(1),Q(5,4)],[2,3,5,19],[Q(3),Q(11,2),Q(50)]):
    lam=Q((l-1)*(l+2),2)
    A=lam*(lam+1)/(3*m)
    F=1-2*m/r
    j=lam*r+3*m
    g=3*m*F/(r*j)
    dw=g*F*(1/(r-2*m)-2/r-lam/j)
    rw=F*(l*(l+1)-6*m/r)/r**2
    ze=2*F*(lam**2*(lam+1)*r**3+3*m*lam**2*r**2+9*m**2*lam*r+9*m**3)/(r**3*j**2)
    require((rw,ze)==(2*A*g+g**2-dw,2*A*g+g**2+dw),(m,l,r))
print('36 independent radial pairs')
