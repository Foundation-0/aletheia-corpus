import ast,sys,runpy,json,contextlib,io,subprocess
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from collections import Counter
out=Counter()
def require(ok, key):
    if not ok: raise ValueError(key)
    out[key]+=1
class Exact(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,(ast.Div,ast.Pow)):
            return ast.copy_location(ast.Call(ast.Name('exact_result',ast.Load()), [node], []),node)
        return node
def exact_result(value):
    require(not isinstance(value,(float,complex)), 'runtime_div_or_power')
    return value
def instrument(path):
    mod = ast.parse(path.read_text())
    require(not any(isinstance(n,ast.Assert) or isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) for n in ast.walk(mod)), 'syntax')
    code=compile(ast.fix_missing_locations(Exact().visit(mod)),str(path),'exec')
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(code,{'exact_result':exact_result,'__name__':'__main__'})
    require(buf.getvalue()==path.with_name('CERT.json').read_text(),'instrumented_certificate')
def mutate(path, replacements):
    for old,new in replacements:
        s=path.read_text()
        require(s.count(old)==1,'matched_change')
        r=subprocess.run([sys.executable,'-I','-B','-O','-'],input=s.replace(old,new),text=True,capture_output=True)
        require(r.returncode!=0 and 'ValueError:' in r.stderr and not r.stdout,'mutation_killed')
        print(old,new,r.stderr.splitlines()[-1][:140])
g,f=map(Path,sys.argv[1:])
for p in (g,f): instrument(p)
mutate(g, [('sign*2*b*field*chi','-sign*2*b*field*chi'),('B*(32-B/32)','B*(32+B/32)'),('S == (w-4)*lam-4','S == (w-4)*lam+4'),('(q-3)*chi,','(q+3)*chi,'),('2*l) == l','3*l) == l')])
mutate(f,[('eps-delta*c**n','eps+delta*c**n'),('e = carries(m, j)','e = 0'), ('carry //= 2','carry = 0'), ('2*(Y-X)/c**n','2*(X-Y)/c**n'),('1-valuation(2, p)-2*n','1-valuation(2, p)-n')])
# Independent checks against the repository source input and a larger cone.
G=runpy.run_path(str(g))
source=ast.parse(g.parents[2].joinpath('research/robust-spectral-stability-202612/verify.py').read_text())
funcs=[n for n in source.body if isinstance(n,ast.FunctionDef) and n.name=='hessian']
ns={'Q':Q}
exec(compile(ast.Module(funcs,[]),'repo','exec'),ns)
for k,z,B,L in product([Q(1,4),Q(2),Q(15)], [Q(0),Q(-1,2),Q(4)],[Q(1,10),Q(1),Q(9,5)],[Q(-1,2),Q(3,2),Q(10)]):
    require(G['hessian'](k*k*(1+z)**2,B,L)==ns['hessian']((k,z,B,L)), 'upstream_energy')
values=[Q(1,10**6),Q(1,100),Q(1,3),Q(1,2),Q(9,10), Q(1),Q(7,4),Q(2),Q(3),Q(5),Q(100),Q(10**6)]
for x,y,extra in product(values,values,[0,1,1000]):
    r,B,L=2*(1+x)*(1+y),2*x/(1+x),1/y+extra
    H=G['hessian'](r,B,L)
    tr,F=G['moments'](H)
    require(1<tr*tr/F<Q(66,65) and (G['det'](H)>0)==(extra>0),'positive_side')
F=runpy.run_path(str(f))
for m,N,ratio in product([1,2,3,6,9,23,40,65],[0,1,3,6,12,23],[Q(-33,17),Q(7,16),Q(-8,15),Q(2**17+1,37),Q(-1),Q(0)]):
    cols,d=F['polynomial'](N,m,ratio)
    val=sum(((ratio/2**N)-Q(-1,2)**j)**m / (3*2**j)**m for j in range(N+1))
    def v2_int(z):
        return (z & -z).bit_length()-1
    got=None if not val else v2_int(val.numerator)-v2_int(val.denominator)
    bit=F['first_bit'](cols)
    require(got==(None if bit is None else bit-m*(2*N+v2_int(d))), 'moment_stress')
print(json.dumps(out,sort_keys=True))
