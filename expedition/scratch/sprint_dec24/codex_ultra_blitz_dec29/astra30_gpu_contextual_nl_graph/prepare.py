"""Import only the exact sealed joint core arrays. The prior heads are excluded."""
import hashlib
import json
from pathlib import Path
import numpy as np

REF=Path('../astra28_gpu_unified_nl_graph')


def prepare(seeds):
    pins={name:sha for sha,name in (r.split('  ',1) for r in (REF/'SHA256SUMS').read_text().splitlines())}
    def verified(name):
        path=REF/name
        if hashlib.sha256(path.read_bytes()).hexdigest()!=pins[name]:
            raise ValueError(name)
        return path
    cores={}
    for seed in seeds:
        receipt=json.loads(verified(f'raw/J{seed}.json').read_bytes())
        for arm in 'AC':
            record=receipt['arms'][arm]
            path=f'weights/{arm}{seed}.npz'
            src=verified(path)
            with np.load(src) as old:
                arrays={k:old[k] for k in old.files if '/' not in k}
            h=hashlib.sha256(b''.join(a.tobytes() for a in arrays.values())).hexdigest()
            if (h!=record['final'] or sum(a.size for a in arrays.values())!=2240256 or
                record['file']!=pins[path] or any(a.dtype!='<f4' for a in arrays.values())):
                raise ValueError(path)
            if Path(path).exists():
                raise FileExistsError(path)
            np.savez(path,**arrays)
            cores[arm+str(seed)]=dict(final=h,params=2240256,original=pins[path],
                file=hashlib.sha256(Path(path).read_bytes()).hexdigest())
    return cores
