import ast, hashlib, json
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

raw = (here / 'normal.json').read_bytes()
for mode in ('normal','optimized','warnings'):
    if raw != (here / f'{mode}.json').read_bytes() or (here / f'{mode}.err').stat().st_size:
        raise ValueError(mode)
for src in [*base.glob('*.py'), *here.glob('*.py')]:
    if any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(src.read_bytes()))):
        raise ValueError(src)
prior = base / 'checks/normal.json'
cfg = json.loads((base/'stage1.json').read_bytes())
new = json.loads((base/'stage1_v1_1.json').read_bytes())
if new != dict(cfg,output=cfg['output']+'-v1_1'):
    raise ValueError('config delta')
expected = prior.read_bytes()
for old, newval, count in [
    (sha(base/'stage1.json'), sha(base/'stage1_v1_1.json'), 1),
    (sha(base/'pilot_stage1.py'), sha(base/'pilot_stage1_v1_1.py'), 1),
    (str(base/'pilot_stage1.py'), str(base/'pilot_stage1_v1_1.py'), 1),
    (cfg['output']+'/', new['output']+'/', 3)]:
    if expected.count(old.encode()) != count:
        raise ValueError(old)
    expected = expected.replace(old.encode(),newval.encode())
if raw != expected:
    raise ValueError('unexpected byte delta')
print('3 identical v1.1 receipts, empty stderr, zero bare asserts. Raw v1.0 match:', raw == prior.read_bytes())
print('Exact byte match to v1.0 with only hash, script path and checkpoint path substitutions.')
print('Differing fields:', sorted(k for k,v in json.loads(raw).items() if json.loads(prior.read_bytes())[k]!=v))
