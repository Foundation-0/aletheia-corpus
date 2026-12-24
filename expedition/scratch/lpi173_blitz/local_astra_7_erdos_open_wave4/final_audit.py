import ast, sys, json,re,os,hashlib,pathlib
w = pathlib.Path(os.environ["W"])
s = pathlib.Path(os.environ["S"])
want = {"README.md","Erdos700.lean","Examples700.lean","Five.lean","Triples.lean","verify.py","verify.sh","lean-toolchain"}
def require(t,m):
    if not t: raise ArithmeticError(m)
require({x.name for x in s.iterdir()} == want, "extra files")
files=sorted(s.iterdir()) + [w/'PR_BODY.md', w/'HEADLINER_ENTRY.json']
for p in files:
    t=p.read_text()
    require(not re.search(r'/home/|LPI-|SOP-|CS-|EXP-|cloud|neon|duo-|sol|astra|Co-Authored-By|google|openai|deepmind|GPT|codex|anthropic',t,re.I),p)
    if p.suffix=='.lean':
        require(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|partial)\b',t),p)
        ns=re.findall(r'^theorem (\S+)',t,re.M)
        reports=re.findall(r'^#print axioms Erdos700\.(\S+)',t,re.M)
        reports=[x.removeprefix("Five.").removeprefix("Triples.") for x in reports]
        require(ns==reports,p)
        print(p.name,len(ns),'public',len(re.findall('^private theorem',t,re.M)),'private')
    if p.suffix=='.py':
        for x in ast.walk(ast.parse(t)):
            require(not isinstance(x,(ast.Assert, ast.Div)),x)
            require(not isinstance(x,ast.Constant) or not isinstance(x.value,(float,complex)),x)
            require(not isinstance(x,ast.Name) or x.id not in ('float','complex'),x)
    if p.suffix=='.json': json.loads(t)
doc=(s/'README.md').read_text()
from math import gcd,comb
for n,k,g,B in re.findall(r'^\| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$',doc,re.M):
    n,k,g,B=map(int,(n,k,g,B))
    require(n%B==0 and g<B and gcd(n,comb(n,k))==g,n)
require((w/'r1').read_bytes()==(w/'r2').read_bytes()==(w/'r3').read_bytes(),'parity')
with (w/'SHA256SUMS').open("w") as o:
    for p in files:
        print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name,sep='  ',file=o)
print("source audit passed")
