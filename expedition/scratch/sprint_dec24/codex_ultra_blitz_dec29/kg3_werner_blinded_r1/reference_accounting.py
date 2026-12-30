"""Ancillary inspection of the candidate's older cache and printed enclosures.
This diagnostic has no role in the independent proof. No candidate code is run."""
import ast, gzip, json, hashlib
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from decimal import Decimal as Dec, localcontext
root=Path.home()/'.cache/aletheia-snaps/kg3_werner_blinded_r1'
src=(root/'verify_kg3_werner.py').read_text()
tree=ast.parse(src)
sites=sorted((n.lineno,ast.get_source_segment(src,n)) for n in ast.walk(tree)
             if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div))
print('division sites',len(sites))
for site,text in sites: print(site,text)
for node in ast.walk(tree):
    if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant) and type(node.value) in (float,complex)):
        raise ValueError('non-exact source')
raw=gzip.decompress((root/'kg3_certificate.json.gz').read_bytes())
cert=json.loads(raw)
prior=json.loads(gzip.decompress((root/'kg3_analysis.json.gz').read_bytes()))
if hashlib.sha256(raw).hexdigest()!=prior['sha']:
    raise ValueError('wrong cache')
def ceil(x,b):
    return F(-(-(x.numerator<<b)//x.denominator),1<<b)
def dec(x):
    return Dec(x.numerator)/Dec(x.denominator)
def dy_sqrt(q):
    return F(isqrt(q.numerator*2**160//q.denominator),1<<80)
def fine(bits,first,r):
    u=F(first,2**bits)
    arg=2*r*r/(u*(2-u)) if 2*r<=u else 2*r
    high=ceil(N*(dy_sqrt(arg)+F(1,2**80)),80)
    x=F(1,2**(bits+1))/r
    # Approximate only the candidate exp_up by high precision exp.
    return F(dec(high).exp())*x**4/(1-x)
with localcontext() as ctx:
    ctx.prec=60
    N=cert['N']
    M=F(*prior['mass'])
    A=F(*prior['alias'])
    B=F(*prior['rnd'])
    cnt=prior['cnt']
    unit=F(1,2**60)
    hs=[M,(prior['m1']+cnt)*unit,(prior['m2']+cnt)*unit]
    fs=[fine(bits,a,F(*r)) for bits,a,r in zip([20,24,28],[32769,4096,0],cert['radii'])]
    s,ss=[dy_sqrt(i*(2-i)) for i in (F(1,32),F(1,4096))]
    mid=F(N,2**20)/s
    g=24*B
    estimates={
        'fine':sum(x*y for x,y in zip(hs,fs)),
        'coarse':sum(x*F(*y) for x,y in zip(hs,prior['worst']))*F(3,2),
        'integer weights':4*cnt*unit,
        'arguments':(2*N*M/s+2*N*hs[1]/ss+N*N*hs[2])/2**47,
        'midpoint':M*mid**2*(1+mid)/2**16,
        'derivatives':M/2**45,
        'recurrence':(M+4*cnt*unit)*g*1702**2*(24+4*g)/2**80,
        'moments and conversion':1025*g*unit+M/2**40,
        'strip':A}
    print('Mass',dec(M),'ceil charged',*[dec(v) for v in hs])
    for k,v in estimates.items(): print(k,dec(v))
    overall=ceil(sum(estimates.values())-A,80)+ceil(A,80)
    print('nominal e',dec(overall))
    vals=[F((2*n+1)*v,n*(n+1)<<140) for n,v in zip(range(1,N+1,2),prior['lam'])]
    tail=sum(abs(x) for x in vals[1:])
    old=F(sum(-(-(abs(v)+overall*F(2*n+1,n*(n+1)))*2**80//1)
                 for n,v in zip(range(3,N+1,2),vals[1:])),2**80)
    print('cache center c1',dec(vals[0]),'central tail',dec(tail))
    print('cache c1 lower',dec(vals[0]-F(3,2)*overall),'cache S upper',dec(old))
    def v(e,s):
        return F(*cert['root'])*(vals[0]-F(3,2)*e)/(1+F(17823,10000)*s)
    print('cache nominal v with current charges',dec(v(overall,old)))
    low=F(106186946,10**15)
    print('conservative v just from output',dec(F(691986372784586,10**15)*F(*cert['root'])/(1+F(17823,10000)*(low+F(1,10**15)))))
    rec=F(69198527604950,10**14)
    print('old decimal product',dec(rec*F(1445117453523,10**12)))
    target=F(*cert['v_cert'])
    print('new K',dec(1/target),'K delta',dec(F(1445117453523,10**12)-1/target))
    print('v delta',target-rec)
    direct=[F(line.split()[1]) for line in Path('numerical_coefficients.tsv').read_text().splitlines()]
    diffs=[abs(i-j) for i,j in zip(direct,vals)]
    print('cache-vs-direct max / sum',dec(max(diffs)),dec(sum(diffs)))
