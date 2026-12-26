"""Run once with python -B submit.py --launch. No secrets or data are forwarded."""

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import zlib
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.chdir(Path(__file__).resolve().parent)
image = "pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime"
files = {
    k: Path(k).read_text() for k in ["experiment.py", "codec.py", "data.py", "gauge.py"]
}
blob = base64.b64encode(zlib.compress(json.dumps(files).encode(), 9)).decode()
bootstrap = """import sys,os,json,tempfile,zlib,base64,subprocess
from pathlib import Path
os.chdir(tempfile.mkdtemp())
for name,txt in json.loads(zlib.decompress(base64.b64decode(sys.argv[1]))).items():
 Path(name).write_text(txt)
os.environ.update(STRIKE2_HF_JOB='1',RAYON_NUM_THREADS='6',OMP_NUM_THREADS='2',PYTHONHASHSEED='17',PYTHONDONTWRITEBYTECODE='1')
print('Installing pinned dependencies',flush=True)
subprocess.check_call([sys.executable,'-m','pip','install','--no-cache-dir','--disable-pip-version-check','-q','pyarrow==22.0.0','tokenizers==0.23.3','zstandard==0.25.0'])
os.execv(sys.executable,[sys.executable,'-Bu','experiment.py'])
"""
args = [
    "hf",
    "jobs",
    "run",
    "--flavor",
    "l4x1",
    "--timeout",
    "45m",
    "--detach",
    "--name",
    "strike2-act6-pygauge",
    "--attempts",
    "1",
]
launch = sys.argv[1:] == ["--launch"]
if not launch:
    args += ["--dry-run"]
args.extend([image, "python", "-u", "-c", bootstrap, blob])
if launch and Path("submission.json").exists():
    sys.exit("Already submitted")
r = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
print(r.stdout.replace(blob, "[packed scripts]"))
if launch:
    ids = list(dict.fromkeys(re.findall(r"\b[0-9a-f]{24}\b", r.stdout)))
    Path("submission.json").write_text(
        json.dumps(
            dict(
                job_ids=ids,
                output=r.stdout,
                exit=r.returncode,
                image=image,
                timeout="45m",
                flavor="l4x1",
                usd_per_hour=0.8,
                source_sha256={
                    k: hashlib.sha256(v.encode()).hexdigest() for k, v in files.items()
                },
            ),
            indent=2,
        )
        + "\n"
    )
sys.exit(r.returncode)
