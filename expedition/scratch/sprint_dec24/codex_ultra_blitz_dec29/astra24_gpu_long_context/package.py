"""Seal only study materials. Exclude launcher logs and unrelated working files."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

root = Path(__file__).resolve().parent
paths = ['PREREGISTRATION.json','PREREGISTRATION.sha256','ENVIRONMENT.json','CORPUS.json',
         'RECEIPTS.sha256','ASTRA24_GPU_REPORT.md','SCALING.html','scan_arrays.npz',
         'R4.json','CPU_REPLAY.json','VERDICTS.json','NVML.json','MUTATIONS.json']
for pattern in ['*.py', '*.csv', '*.sh', 'r4/*.stdout', 'raw/*']:
    paths.extend(str(f.relative_to(root)) for f in root.glob(pattern))
paths.sort()
if len(set(paths)) != len(paths):
    raise ValueError('duplicate path')
checks = {name:sha256((root/name).read_bytes()).hexdigest() for name in paths}
(root/'SHA256SUMS').write_text(''.join(f'{digest}  {name}\n' for name,digest in checks.items()))
archive = root/'ASTRA24_GPU.zip'
with ZipFile(archive, 'w', ZIP_DEFLATED, compresslevel=6) as z:
    for name in paths + ['SHA256SUMS']:
        z.write(root/name, name)
with ZipFile(archive) as z:
    for name, digest in checks.items():
        data = z.read(name)
        if sha256(data).hexdigest() != digest:
            raise ValueError(name)
        if not name.endswith('.npz') and (b'/'+b'home/' in data or b'~/' + b'Projects/' in data):
            raise ValueError('host path '+name)
print(len(paths), 'files verified in archive, plus manifest')
