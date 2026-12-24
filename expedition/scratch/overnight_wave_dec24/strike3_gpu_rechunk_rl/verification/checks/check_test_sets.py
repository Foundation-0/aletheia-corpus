"""Independent grammar log score and literal overlap audit. CPU, NumPy required."""
import hashlib
import json
from pathlib import Path
import numpy as np

root = Path(__file__).resolve().parents[2]
corpora = json.loads((root/'STAGE1_VERDICT.json').read_text())['KG-ML-1']['corpora']


def verify(raw, key):
    if hashlib.sha256(raw).hexdigest()!=key:
        raise ValueError('corpus drift')


n = 32768
rng = np.random.default_rng(2027)
draws = rng.integers(8,size=n+1)
steps = (draws>=4).astype(int)+(draws>=6)+(draws==7)
states = (rng.integers(16)+np.cumsum(steps))%16
extra = rng.integers(16,size=n)
symbols = np.empty((n,3),dtype=np.uint8)
symbols[:,0] = (5*states[:-1]+7)%16+16
symbols[:,1] = extra+32
symbols[:,2] = states[1:]
buf = np.empty((n,3,2),dtype=np.uint8)
buf[:,:,0] = symbols
buf[:,:,1] = symbols+64
verify(buf.tobytes(),corpora['grammar']['test_sha256'])
for m in (16,32):
    bits = 4*(n+n//m) + int(np.array([1,2,3,3])[steps[1:]].sum())
    print('Grammar oracle',m,'triples',bits,'bits',bits/buf.size,'BPB on realised sample')

if 'cpython' in corpora:
    info = corpora['cpython']
    data = []
    for split in ('train','test'):
        content = b'\n'.join((Path('/usr/lib/python3.14')/f).read_bytes() for f in info[split+'_files'])
        raw = bytes(min(b,127) for b in content)
        verify(raw,info[split+'_sha256'])
        data.append(raw)
    train,test = data
    for size in (96,192):
        blocks = len(test)//size
        # Literal matches anywhere, including across training block boundaries.
        seen = sum(test[i*size:(i+1)*size] in train for i in range(blocks))
        print('CPython full',size,'byte test blocks also present in train',seen,'/',blocks)
