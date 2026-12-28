import ast,copy,json,sys
from concurrent.futures import ProcessPoolExecutor
P=sys.argv[1]; src=open(P+'/src/verify_package.py').read(); tree=ast.parse(src)
FN={f.name for f in tree.body if isinstance(f,ast.FunctionDef) and (f.name.startswith(('check_','demand')) or f.name in('grow','split_by_edge','is_table','head_is'))}-{'check_sums'}
rows=json.load(open(P+'/certificates.json'))+json.load(open(P+'/mutants.json'))
SW={ast.GtE:ast.Gt,ast.Gt:ast.GtE,ast.LtE:ast.Lt,ast.Lt:ast.LtE}
def sites():
    out=[]
    for f in tree.body:
        if isinstance(f,ast.FunctionDef) and f.name in FN:
            for n in ast.walk(f):
                if isinstance(n,ast.Compare):
                    for i,o in enumerate(n.ops):
                        if type(o) in SW: out.append((f.name,n.lineno,n.col_offset,i,'swap'))
                    if type(n.ops[-1]) in SW:
                        out.append((f.name,n.lineno,n.col_offset,0,'+1')); out.append((f.name,n.lineno,n.col_offset,0,'-1'))
    return out
def run(s):
    t=copy.deepcopy(tree)
    for f in t.body:
        if isinstance(f,ast.FunctionDef) and f.name==s[0]:
            for n in ast.walk(f):
                if isinstance(n,ast.Compare) and (n.lineno,n.col_offset)==s[1:3]:
                    if s[4]=='swap': n.ops[s[3]]=SW[type(n.ops[s[3]])]()
                    else: n.comparators[-1]=ast.BinOp(n.comparators[-1],ast.Add(),ast.UnaryOp(ast.USub(),ast.Constant(1)) if s[4]=='-1' else ast.Constant(1))
    ast.fix_missing_locations(t)
    g={'__name__':'m','__file__':P+'/src/x.py'}; exec(compile(t,'m','exec'),g)
    k=0
    for r in rows:
        try: v=g['verdict'](r['kind'],r['fields'])
        except Exception: v=-1
        k+=v!=r['code']
        if k: return s,1
    return s,0
if __name__=='__main__':
    S=sites()
    with ProcessPoolExecutor(4) as e: R=list(e.map(run,S))
    L=src.split('\n')
    for s,k in R:
        if not k: print('SURVIVES',s,L[s[1]-1].strip()[:110])
    print(len(S),'changes',sum(k for _,k in R),'noticed')
