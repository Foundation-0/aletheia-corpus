set -eu
python3 -I -B - "$@" <<'PY'
from pathlib import Path
import hashlib,resource,subprocess,sys,time
script,cert=sys.argv[1:3]
baseline=None
ref=Path(cert).read_bytes() if Path(cert).exists() else None
for flags in ('-I -B','-I -O -B','-I -B -W error'):
    now=time.monotonic()
    r=subprocess.run([sys.executable,*flags.split(),script],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    data=Path(cert).read_bytes()
    if ref is not None and ref!=data: raise RuntimeError('certificate drift')
    if r.stderr or baseline and baseline!=(r.stdout,data):raise RuntimeError('output drift')
    baseline=r.stdout,data
    mem=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if mem>=500*1024:raise RuntimeError('RSS')
    print(flags,'PASS',hashlib.sha256(data).hexdigest(),mem,round(time.monotonic()-now,3),flush=True)
print(baseline[0].decode())
PY
