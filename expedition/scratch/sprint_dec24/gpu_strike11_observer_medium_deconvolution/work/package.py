from pathlib import Path
import json, hashlib, shutil, sys
w=Path.cwd()
o=Path(sys.argv[1])
d=w.parent/'deliverable'
s=d/'src'
r=d/'results'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,item):
    p.write_text(json.dumps(item,indent=2)+'\n')
files='data.py dispatch.py project.cu dispatcher.cu telemetry.py inventory.json depth.py profile_run.py quality.py models.py packing.py launch.py build.sh strike11.py'.split()
pins={}
for name in files:
    f=o/'src'/name
    text=f.read_text()
    if name=='strike11.py':
        name='experiment.py'
        text=text[:text.index('if __name__')]+text[text.index('import torch\n'):]
        text=text.replace('hub / "models--Qwen--Qwen2.5-0.5B" / "snapshots" / QREV','next(hub.glob("models--*/snapshots/" + QREV))')
    if name=='depth.py':
        text=text[:text.index('def calibrate(')]
    if name=='profile_run.py':
        text=text[:text.index('def profile(')]
    if name=='quality.py':
        text=text[:text.index('def run(')]
    if name=='launch.py':
        text=text[:text.index('                    if cmd ==')]+'''                    if cmd == "experiment":
'''+text[text.index('                        os.environ["NATIVE_LIB"]'):]
    (s/name).write_text(text.replace('strike11','experiment').rstrip()+'\n')
    pins[name]=sha(f)
(s/'build.sh').chmod(0o755)
base=json.loads((Path(sys.argv[2]).parent/'results/inputs.json').read_text())
base['runtime_files']={k.replace('_dory2',''):v for k,v in base['runtime_files'].items()}
base['corpus']['train']='e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7'
write(r/'inputs.json',dict(frozen=[line.split()[0] for line in (w/'preregistration.sha256').read_text().splitlines()],
    measured_sources=pins,projection=base,prefix=dict(revision='060db6499f32faf8b98477b0a26969ef7d8b9987',
    hashes={line.split()[1]:line.split()[0] for line in (w/'pilot.sha256').read_text().splitlines()})))
for stage in ('lens','pilot','11','22','33'):
    for ext in ('json','csv.gz','nvml.json','mib','util'):
        src=o/f'strike11-{stage}.{ext}'
        if src.exists():
            shutil.copyfile(src,r/f'experiment-{stage}.{ext}')
f=s/'experiment.py'
t=f.read_text()
(s/'decisions.py').write_text('import math\nfrom statistics import mean\n\n\n'+t[t.index('def decide'):t.index('import torch')].rstrip()+'\n')
f.write_text(t[:t.index('def decide')]+t[t.index('import torch'):])
import gzip
if (o/'reference-lens.json').exists():
    for src in o.glob('reference-lens.*'):
        shutil.copyfile(src,r/src.name)
    (s/'reference.py').write_text((w/'reference.py').read_text().replace('strike11','experiment'))
for p in r.glob('*.gz'):
    plain=gzip.decompress(p.read_bytes())
    p.write_bytes(gzip.compress(plain,mtime=0))
    if gzip.decompress(p.read_bytes())!=plain: raise ValueError('trace')
t=f.read_text()
f.write_text('"""Guarded projection, prefix and stopping experiments."""\nfrom statistics import mean, median\n\n'+t[t.index('import torch'):])
