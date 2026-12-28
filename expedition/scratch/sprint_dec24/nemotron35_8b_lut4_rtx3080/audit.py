import os, sys, json, hashlib, collections
from pathlib import Path
base=Path(__file__).resolve().parent
root=base.parents[2]
assert root == Path.home()/'Projects/expedition'
suffixes=('.safetensors','.bin','.pt','.gguf','.slqi','.slqw','.slhs','.slgb')
def inventory():
    seen={}
    for d,_,fs in os.walk(root,onerror=lambda e: (_ for _ in ()).throw(e)):
        for f in fs:
            if f.lower().endswith(suffixes):
                p=Path(d)/f
                st=p.lstat()
                seen[hashlib.sha256(str(p.relative_to(root)).encode()).hexdigest()]=[st.st_size,st.st_mtime_ns, p.suffix.lower()]
    return seen
a=inventory()
before=base/'baseline_inventory.json'
if sys.argv[1]=='baseline':
    with before.open('x') as f:json.dump(a,f,sort_keys=True)
b=json.loads(before.read_text())
result=dict(before=len(b),after=len(a),by_suffix=collections.Counter(v[2] for v in a.values()),new=len(a.keys()-b.keys()),removed=len(b.keys()-a.keys()),changed=sum(a[k]!=b[k] for k in a.keys()&b.keys()),task_files=sum(p.name.lower().endswith(suffixes) for p in base.rglob('*')))
print(result)
if sys.argv[1]=='check':
    (base/'workspace.json').write_text(json.dumps(result,indent=2)+'\n')
    assert result['task_files']==0
