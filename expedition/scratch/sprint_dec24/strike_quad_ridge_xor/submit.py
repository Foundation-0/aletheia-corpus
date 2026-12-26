"""Dry-run by default. Pass --launch once to spend HF compute."""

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

os.chdir(Path(__file__).resolve().parent)
assert os.environ.get("CUDA_VISIBLE_DEVICES") == "" and os.environ.get("WEIGHTS") == "0"
launch = sys.argv[1:] == ["--launch"]
if launch and Path("submission.json").exists():
    sys.exit("Already submitted")
src = Path("strike.py").read_bytes()
compile(src, "strike.py", "exec")
payload = base64.b64encode(zlib.compress(src, 9)).decode()
bootstrap = (
    """import os,tempfile,base64,zlib
os.chdir(tempfile.mkdtemp())
open('strike.py','wb').write(zlib.decompress(base64.b64decode('%s')))
os.environ.update(QUAD_CLOUD='1',WEIGHTS='0',OMP_NUM_THREADS='2',PYTHONDONTWRITEBYTECODE='1')
os.execvp('timeout',['timeout','-k','3','885','python','-Bu','strike.py'])"""
    % payload
)
image = "pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime"
with tempfile.TemporaryDirectory(prefix="quadridge-") as folder:
    base = Path("/usr/lib/python3.14")
    packed = Path(folder) / "cpython.zip"
    with zipfile.ZipFile(packed, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for root, count in [(base, 154), (base / "email", 20)]:
            files = sorted(root.glob("*.py"))
            docs = [f.read_bytes() for f in files]
            digest = hashlib.sha256(b"\n".join(docs)).hexdigest()
            assert len(files) == count and digest.encode() in src
            for f, doc in zip(files, docs):
                z.writestr(str(f.relative_to(base)), doc)
    cmd = [
        "hf",
        "jobs",
        "run",
        "--flavor",
        "l4x1",
        "--timeout",
        "35m",
        "--attempts",
        "1",
        "--detach",
        "--format",
        "human",
        "--name",
        "quad-ridge-xor",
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
    output = (result.stdout + "\n" + result.stderr).replace(payload, "<script>")
    ids = list(dict.fromkeys(re.findall(r"\b[0-9a-f]{24}\b", output)))
    if launch and (ids or result.returncode == 0):
        Path("submission.json").write_text(
            json.dumps(
                dict(
                    ids=ids,
                    image=image,
                    flavor="l4x1",
                    timeout="35m",
                    source=hashlib.sha256(src).hexdigest(),
                    input_sha256=hashlib.sha256(packed.read_bytes()).hexdigest(),
                ),
                indent=2,
            )
            + "\n"
        )
    print("Exit", result.returncode, "job count", len(ids))
    if result.returncode or not launch:
        print(output[:1200])
    sys.exit(result.returncode)
