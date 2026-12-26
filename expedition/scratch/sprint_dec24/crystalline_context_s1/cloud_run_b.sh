#!/usr/bin/env bash
set -euo pipefail
export HF_HOME=/tmp/hf_cache HF_HUB_DISABLE_PROGRESS_BARS=1 HF_HUB_DISABLE_IMPLICIT_TOKEN=1
unset HF_HUB_OFFLINE TRANSFORMERS_OFFLINE
export OMP_NUM_THREADS=3 MKL_NUM_THREADS=3
base=/mnt/lpi328b_s1
out="$base/out"
mkdir -p "$out/ckpt"
work=$(mktemp -d /tmp/crystalline.XXXXXXXX)
cd "$work"
cp "$base/in/"{cloud_*.py,cloud_run_b.sh,packed.py,gates.py,sensors.py,partition_and_nulls.py,PROTOCOL.md,manifest_b.json,manifest_b.sha256} .
run_stage() {
    sha256sum -c manifest_b.sha256
    echo 'afad53febf8ec0b6d1fc817f1fc36052d1bf88e25444041368e2c7e0bc191fd4  manifest_b.json' | sha256sum -c -
    python -I -B -u - <<'PY'
from importlib import metadata
import subprocess,sys
import torch,triton
print('Runtime',torch.__version__,torch.version.cuda,triton.__version__)
if not torch.__version__.startswith('2.6.0') or torch.version.cuda!='12.4':
    raise RuntimeError('unexpected image')
missing=[]
for spec in ('transformers==4.51.3','accelerate==1.6.0','safetensors','nvidia-ml-py','scipy'):
    try:
        metadata.version(spec.split('=')[0])
    except metadata.PackageNotFoundError:
        missing.append(spec)
if missing:
    with open('constraints.txt','w') as f:
        for pkg in ('torch','triton'):
            f.write(pkg+'=='+metadata.version(pkg)+'\n')
    subprocess.run([sys.executable,'-m','pip','install','-q','--disable-pip-version-check',
                    '-c','constraints.txt',*missing],check=True)
PY
    python -I -B -u - <<'PY'
import json
from pathlib import Path
from huggingface_hub import hf_hub_download, get_hf_file_metadata, hf_hub_url
m=json.loads(Path('manifest_b.json').read_bytes())['model']
print('Downloading',m['repo'],m['revision'])
try:
    url=hf_hub_url(m['repo'],'model.safetensors',revision=m['revision'])
    info=get_hf_file_metadata(url,token=False)
    if info.commit_hash!=m['revision'] or info.xet_file_data.file_hash!=m['weight_blob']:
        raise SystemExit('Wrong Hub revision or Xet file ID')
    print('Verified Xet file ID',info.xet_file_data.file_hash)
    p=hf_hub_download(m['repo'],'model.safetensors',revision=m['revision'],token=False)
except Exception as e:
    raise SystemExit('Model download failed, '+type(e).__name__) from None
Path('model.path').write_text(p)
PY
    export MODEL_FILE
    MODEL_FILE=$(cat model.path)
    python -I -B -u cloud_monitor.py
}
# Close the bucket log before returning the monitor's exit status.
run_stage 2>&1 | tee "$out/run.log"
