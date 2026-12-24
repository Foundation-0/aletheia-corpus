"""CUDA_VISIBLE_DEVICES='' python -B submit.py [--launch]. Defaults to an HF dry run."""

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import zipfile
import zlib
from pathlib import Path

from corpus import corpus

os.chdir(Path(__file__).resolve().parent)
assert os.environ.get("CUDA_VISIBLE_DEVICES") == ""
launch = sys.argv[1:] == ["--launch"]
if launch and Path("submission.json").exists():
    sys.exit("Submission already exists")
files = {
    name: Path(name).read_text()
    for name in ["common.py", "checks.py", "language.py", "recall.py", "ops.py", "models.py", "main.py", "bench.py", "corpus.py"]
}
payload = base64.b64encode(zlib.compress(json.dumps(files).encode(), 9)).decode()
bootstrap = (
    """import os,tempfile,json,zlib,base64,sys
os.chdir(tempfile.mkdtemp())
for f,b in json.loads(zlib.decompress(base64.b64decode('%s'))).items(): open(f,'w').write(b)
os.environ.update(STRIKE1B_REMOTE='1',OMP_NUM_THREADS='2',PYTHONDONTWRITEBYTECODE='1')
os.execvp('timeout',['timeout','-k','5','1770','python','-Bu','main.py'])"""
    % payload
)
image = "pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime"
with tempfile.TemporaryDirectory(prefix="strike1b-") as folder:
    packed = Path(folder) / "cpython.zip"
    with zipfile.ZipFile(packed, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for split, (docs, meta) in corpus().items():
            names = sorted(Path(meta["path"]).parent.glob("*.py"))
            for path, body in zip(names, docs, strict=True):
                z.writestr(str(path.relative_to("/usr/lib/python3.14")), body)
    cmd = [
        "hf",
        "jobs",
        "run",
        "--flavor",
        "l4x1",
        "--timeout",
        "30m",
        "--attempts",
        "1",
        "--detach",
        "--format",
        "human",
        "--name",
        "strike1b-ridge-repair",
        "--volume",
        folder + ":/inputs:ro",
        image,
        "python",
        "-c",
        bootstrap,
    ]
    if not launch:
        cmd.insert(3, "--dry-run")
    result = subprocess.run(cmd, text=True, capture_output=True)
    output = (
        (result.stdout + "\n" + result.stderr).replace(payload, "<payload>").strip()
    )
    print(output[:1800])
    if launch:
        ids = list(dict.fromkeys(re.findall(r"\b[0-9a-f]{24}\b", output)))
        info = dict(
            ids=ids,
            output=output,
            image=image,
            timeout="30m",
            flavor="l4x1",
            attempts=1,
            rate=0.80,
            exit=result.returncode,
            source={
                k: hashlib.sha256(v.encode()).hexdigest() for k, v in files.items()
            },
            input_sha256=hashlib.sha256(packed.read_bytes()).hexdigest(),
        )
        Path(
            "submission.json"
            if ids or not result.returncode
            else "submission_error.json"
        ).write_text(json.dumps(info, indent=2) + "\n")
    sys.exit(result.returncode)
