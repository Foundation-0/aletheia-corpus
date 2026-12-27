import json,hashlib
from pathlib import Path
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def read(p): return json.loads(Path(p).read_text())
def save(p,obj):
    p=Path(p)
    t=p.with_suffix('.tmp')
    t.write_text(json.dumps(obj,indent=2,allow_nan=False,ensure_ascii=True)+'\n')
    t.replace(p)
def sha(p):
    with Path(p).open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
