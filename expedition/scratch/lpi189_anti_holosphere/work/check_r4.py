from pathlib import Path
import subprocess,hashlib,json,ast
pkg=Path('../pr_stage/pr_math0_anti_holospheric_cancellation/pkg').resolve()
def digest(b): return hashlib.sha256(b).hexdigest()
def run(f,label):
    src=f.read_bytes()
    tree=ast.parse(src)
    for n in ast.walk(tree):
        if (isinstance(n,ast.Assert) or isinstance(n,ast.Constant) and isinstance(n.value,(float,complex))
                or isinstance(n,ast.Name) and n.id in ('float','complex')):
            raise ValueError(f,n.lineno)
    print(label,'source',digest(src),flush=True)
    outputs=[]
    for name,args in [('normal',[]),('opt',['-O']),('strict',['-W','error'])]:
        r=subprocess.run(['python3','-I','-B',*args,str(f.resolve())],capture_output=True)
        path=Path('work/join')/(label+'-'+name)
        path.with_suffix('.out').write_bytes(r.stdout)
        path.with_suffix('.err').write_bytes(r.stderr)
        print(name,'rc',r.returncode,'stderr',len(r.stderr),digest(r.stdout),flush=True)
        r.check_returncode()
        if r.stderr:raise ValueError(r.stderr)
        outputs.append(r.stdout)
    if len(set(outputs))!=1: raise ValueError(label)
    return outputs[0]
for name in ('inverse_cancellation_exact','tooling_imprint_cancellation'):
    f='verify_'+name+'.py'
    raw=run(Path('work')/f,'source-'+name)
    result=run(pkg/'scripts'/f,'pkg-'+name)
    if name.startswith('tooling'):
        a,b=map(json.loads,[raw,result])
        print(b['triangle_content'],b['control_totals'],b['aggregates'])
        print('positive triangle candidate counts', [r['triangle']['positive'] for r in b['per_query']])
        for row in b['per_query']:
            del row['control'],row['triangle']
        for key in ('per_query','aggregates','real_structures','protocol'):
            if a[key]!=b[key]:raise ValueError(key)
    elif raw!=result:raise ValueError(f)
    else: print(result.decode())
print('PASS')
