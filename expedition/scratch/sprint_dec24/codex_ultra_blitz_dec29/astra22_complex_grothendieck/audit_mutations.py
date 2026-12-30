"""Exercise every true division, then check altered inputs without file hashes."""
import ast
import copy
from fractions import Fraction as F

FILE = "verify_complex_grothendieck.py"
with open(FILE, encoding="utf-8") as source:
    tree = ast.parse(source.read(), FILE)

sites = set()
hits = {}


def division(x,y,site):
    if type(x) not in (int,F) or type(y) not in (int,F) or F not in (type(x),type(y)):
        raise RuntimeError("unsafe operands at %s" % site)
    value = x/y
    if type(value) is not F:
        raise RuntimeError("inexact result at %s" % site)
    hits[site] = hits.get(site,0)+1
    return value


class Instrument(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Div):
            site = "%d.%d"%(node.lineno,node.col_offset)
            sites.add(site)
            return ast.copy_location(ast.Call(ast.Name("division",ast.Load()),
                                               [node.left,node.right,ast.Constant(site)],[]),node)
        return node


for n in ast.walk(tree):
    if (isinstance(n,ast.Assert)
        or isinstance(n,ast.Constant) and isinstance(n.value,(float,complex))
        or isinstance(n,ast.AugAssign) and isinstance(n.op,ast.Div)
        or isinstance(n,ast.Name) and n.id in ("float","complex","eval","exec","pow")
        or isinstance(n,ast.BinOp) and isinstance(n.op,ast.Pow) and isinstance(n.right,ast.UnaryOp)):
        raise RuntimeError("prohibited syntax at %d"%n.lineno)
    if isinstance(n,(ast.Import,ast.ImportFrom)):
        names = [a.name for a in n.names] if isinstance(n,ast.Import) else [n.module]
        if not set(names)<= {"math","fractions","json","gzip","hashlib"}:
            raise RuntimeError("import whitelist")
v = dict(__name__="instrumented",division=division)
exec(compile(ast.fix_missing_locations(Instrument().visit(tree)),FILE,"exec"),v)
v["main"]()
if sites != set(hits):
    raise RuntimeError("unexecuted divisions %r"%(sites-set(hits)))
print("Division audit: %d/%d sites, %d exact Fraction results"%(len(hits),len(sites),sum(hits.values())))


# Cache only pure calculations for unchanged argument tuples in the mutation pass.
# Keys are whole nested values, including all weight/shell entries. No hash gate.
def reuse(function):
    store = {}
    def run(*args):
        key = repr(args)
        if key not in store:
            store[key] = function(*args)
        return store[key]
    return run


for name in ("shell_integrals","blocks","barrier","benchmarks","real_gaussian",
             "results","coordinate_check","check_cover"):
    v[name]=reuse(v[name])

counts = {}
survivors = []


def reject(group,label,test,*args):
    try:
        test(*args)
    except ValueError:
        counts[group] = counts.get(group,0)+1
        return
    survivors.append((group,label))


def changed(record,keys,value=None):
    clone = copy.deepcopy(record)
    obj = clone
    for k in keys[:-1]:
        obj = obj[k]
    k = keys[-1]
    new = obj[k]+1 if value is None else value
    if obj[k]==new and type(obj[k])==type(new):
        raise RuntimeError("unchanged input %r"%(keys,))
    obj[k]=new
    return clone


def variations(group,check,record,items):
    for path,value in items:
        reject(group,path,check,changed(record,path,value))


for d in (2,3,4,5,6,0):
    p = v['read']("complex_"+(str(d) if d else "gaussian"))
    def verify(record):
        return v['verify_complex'](record,d)
    verify(p)
    variations("complex parameters",verify,p,[
        (('d',),None),(('K',),None),(('scale',),None),
        (('params',0),-1),(('params',1),-p['params'][1]),(('params',-1),None)])
    variations("complex weights and tails",verify,p,[
        (('weights',0),p['params'][0]),(('weights',-1),0),
        (('weights',),p['weights'][:-1]),(('moments',0,0,0),None),
        (('moments',1,-1,1),0),(('cost',0),None),(('cost',1),p['cost'][1]-1),
        (('ratio',0),None),(('ratio',1),None)])
    variations("phase sectors and PSD",verify,p,[
        (('pivots',0,3),-1),(('pivots',1,2),None),
        (('pivots',0,4,-1),-1),(('pivots',-1,5,0),0),
        (('pivots',),p['pivots'][:-1])])
    if d:
        variations("zonal transfer",verify,p,[
            (('grid','N'),None),(('grid','tv',0),0),(('grid','loss',0),0),
            (('grid','drift',0),0),(('grid','kernel',1,0),None),
            (('grid','ratio',0),None)])
        reject("asymmetric phase test",str(d),v['phase_test'],d,
               changed(p['grid'],('kernel',0,0),0),p['params'])
    if d in v['CAPS']:
        variations("radial ceiling",verify,p,[
            (('barrier',0),0),(('barrier',),p['barrier'][:-1]),
            (('cap',),None),(('leaves',),None)])
    if d in (0,2):
        variations("recomputed shell weights",verify,p,[
            (('weights',p['N']//2),None),(('weights',-1),None)])
    if d==3:
        bad = [-abs(x) for x in p['params'][1:]]
        bad[0] = -10**13
        reject("harmonic polarity","signed cubic",v["blocks"],d,p["K"],p["params"][0],bad,p["moments"])
        swapped = p["moments"][::-1]
        reject("harmonic polarity","weight signs",v["blocks"],d,p["K"],p["params"][0],p["params"][1:],swapped)

for d in (9,10):
    p=v['read']("real_%d"%d)
    def verify(record):
        return v['verify_real'](record,d)
    verify(p)
    variations("real parameters",verify,p,[
        (('dual',key),None) for key in ('s','slack','tail','split','x0','eps','z0','psd')]+[
        (('dual','rows',i,j),None) for i in range(2) for j in range(5)])
    variations("real grid and values",verify,p,[
        (('witness_rule',0),0),(('coeff',1),0),(('grid','nodes',1,0),None),
        (('grid','weights',-1,1),None),(('result','ratio',0),None),
        (('result','B'),None),(('result','B'),p['result']['B']-1),
        (('result','witness'),None),(('result','Q'),None),
        (('result','quadrature_error',0),0)])
    variations("real tails and covers",verify,p,[
        (('tail_enclosure',j,0),None) for j in range(4)]+[
        (('pivots',0,0,0),None),(('cover',0),p['cover'][0][:-1]),
        (('cover',1),p['cover'][1]+[0]),(('cover',0),[0])])
    c,U,_,rows,tail=v['parameters'](d,p['dual'])
    reject("real tails and covers","zero tail threshold",v['check_tail'],d,c,F(0),U,F(*tail[1]),F(1,100000))
    reject("real tails and covers","too small RHS",v["check_tail"],d,c,F(3,5),F(*tail[2])/2,F(*tail[1]),F(1,100000))
    reject("real tails and covers","false meridian maximum",v["check_cover"],d-1,rows[0][:-1]+(F(0),),p['cover'][0])

for name in ("benchmarks","real_gaussian"):
    p=v['read'](name)
    def verify(record):
        v['check_aux'](name,record)
    verify(p)
    if name=="benchmarks":
        variations("benchmark endpoints",verify,p,[
            (('enclosures',k,i),None) for k in p['enclosures'] for i in (0,1)]+[
            (('roots',k),None) for k in p['roots']])
        for fn in ('haagerup','reeds','order_two'):
            reject("wrong root signs",fn,v[fn],F(1,2),F(51,100))
        for d in (0,2,3,4,5,6):
            reject("wrong root signs",str(d),v['shift'],d,F(1,20),F(1,10))
    else:
        variations("real Gaussian",verify,p,[
            (('params',k,0),None) for k in p['params']]+[
            (('pivots',0,0,0),None),(('ratio',1),None),(('tail',0),0)])
        for k,value in (("C",[3,1]),("u",[1,10]),("a",[1,2]),("b",[1,100]),
                        ("gain",[1,1000]),("small",[1,10])):
            reject("real Gaussian inequalities",k,v['real_gaussian'],changed(p['params'],(k,),value))

q = v["read"]("probes")
v["verify_probes"](q)
for j,row in enumerate(q['rows']):
    variations("Gaussian search cases",v["verify_probes"],q,[
        (("rows",j,"params",1),0),(("rows",j,"weights",0),0),
        (("rows",j,"cost",1),None),(("rows",j,"ratio",1),None),
        (("rows",j,"pivots",-1,3),None)])

# Check selected reversed inequalities in executable code on valid inputs.
# Require a positive baseline before replacing exactly one source fragment.
with open(FILE,encoding="utf-8") as fp:
    code = fp.read()
def change_code(before,after,name,*args):
    if code.count(before)!=1:
        raise RuntimeError("ambiguous replacement "+before)
    v[name](*args)
    m = dict(__name__="mutant")
    exec(compile(code.replace(before,after),FILE,"exec"),m)
    reject("source inequalities",before,m[name],*args)


def cutoff_direction(func):
    captured = []
    def observe(d,c,t,rhs,hi,xi):
        captured.append((rhs,hi))
    env=func.__globals__
    original=env["check_tail"]
    env["check_tail"]=observe
    try:
        _,_,_,_,tail=func(10,v['real_table'](10))
    finally:
        env["check_tail"]=original
    if captured!=[(F(*tail[2]),F(*tail[1]))]:
        raise ValueError("wrong tail endpoint used")


cutoff_direction(v['parameters'])
tmp = dict(__name__="mutant")
exec(compile(code.replace("tail,mu_lo**2*factor,mu_hi,xi","tail,mu_hi**2*factor,mu_hi,xi"),FILE,"exec"),tmp)
reject("source inequalities","upper endpoint used on both sides",cutoff_direction,tmp['parameters'])
change_code("p >= 0,","p <= 0,","ldl",[[1,0],[0,2]])
change_code("0 < lo <= hi","0 < hi < lo","gaussian_exp",1,3)
change_code("0<U<=u","0<U>=u","real_gaussian",v["REAL_GAUSSIAN"])
change_code("2*a-m*bh**2>1>2*b-m*cl**2","2*a-m*bh**2<1<2*b-m*cl**2",
            "shift",0,*v["bracket"](v["ROOTS"]["Davie"]))
change_code("2*p+G<1<2*q+h","2*p+G>1>2*q+h","reeds",*v["bracket"](v["ROOTS"]["Reeds"]))
change_code("**2 <= bound,","**2 >= bound,","parameters",10,v["real_table"](10))
change_code("0<cost[0]<=cost[1]","0<cost[1]<cost[0]","verify_complex",v["read"]("complex_2"),2)
change_code("2*H+F(lam,SCALE)","2*H-F(lam,SCALE)","verify_complex",v["read"]("complex_2"),2)
change_code("gram[a][b]-sum","gram[a][b]+sum","verify_complex",v["read"]("complex_2"),2)

for mat in ([[0,1],[1,2]],[[1,2],[2,1]],[[1,2],[1,3]],[[-1]],[[1,1],[1]]):
    reject("PSD failure modes",repr(mat),v['ldl'],mat)
for data in (b'{"x":1,"x":2}',b'1.5',b'1e4',b'NaN',b'Infinity',b'-Infinity'):
    reject("JSON rejection",repr(data),v['decode'],data)
for obj in (True,False,None,{"n":"3"},[4,True]):
    reject("JSON rejection",repr(obj),v["int_only"],obj)
for group,k in counts.items():
    print("%-30s %d"%(group,k))
print("rejected=%d survivors=%d"%(sum(counts.values()),len(survivors)))
if survivors or sum(counts.values())<100:
    raise RuntimeError("mutation failures %r"%(survivors,))
