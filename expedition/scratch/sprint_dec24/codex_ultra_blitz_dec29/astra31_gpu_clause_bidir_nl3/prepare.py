"""CPU-only transport checks against both archived final checkpoints."""
import hashlib
import json
from pathlib import Path
import numpy as np

REF=Path('../astra30_gpu_contextual_nl_graph')
ORIGIN=Path('../astra28_gpu_unified_nl_graph')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(seeds):
    if sha(REF/'PREREGISTRATION.json')!='f5731a3faf76d1871388756d58543a52f7f41c99081a07d9cbee7aec28b77001':
        raise ValueError('reference seal')
    cores=json.loads((REF/'PREREGISTRATION.json').read_bytes())['cores']
    for base in [ORIGIN,REF]:
        pins={name:sha for sha,name in (r.split('  ',1) for r in (base/'SHA256SUMS').read_text().splitlines())}
        for seed in seeds:
            for arm in 'AC':
                name=arm+str(seed)
                record=cores[name]
                rel=f'weights/{name}.npz'
                src=base/rel
                if sha(src)!=pins[rel] or pins[rel]!=record['file' if base==REF else 'original']:
                    raise ValueError('file '+rel)
                with np.load(src,allow_pickle=False) as z:
                    arrays=[z[k] for k in z.files if '/' not in k]
                digest=hashlib.sha256(b''.join(a.tobytes() for a in arrays)).hexdigest()
                if (digest!=record['final'] or sum(a.size for a in arrays)!=2240256 or
                    any(a.dtype!='<f4' for a in arrays)):
                    raise ValueError('FP32 '+rel)
                if base==REF:
                    with open(rel,'xb') as f:
                        f.write(src.read_bytes())
                    Path(rel).chmod(0o444)
                    if sha(Path(rel))!=record['file']:
                        raise ValueError('local copy '+rel)
                    print(name,digest)
    return cores
