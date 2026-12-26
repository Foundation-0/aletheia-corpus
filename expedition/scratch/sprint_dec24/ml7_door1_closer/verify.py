"""Check CPU R4 receipts and record post-process GPU use under K-06."""
import ast
import hashlib
import json
import subprocess
import sys
from pathlib import Path
root=Path(__file__).resolve().parent
file=root/"door1_ml7_closer.py"
if sys.argv[1:]==["--post"]:
    raw=subprocess.check_output(["nvidia-smi","--query-gpu=memory.used,memory.total","--format=csv,noheader,nounits"],text=True)
    used,total=map(int,raw.strip().split(","))
    if used>=50 or total!=8192:
        raise RuntimeError("GPU idle check failed")
    print(json.dumps({"used_MiB":used,"total_MiB":total}))
else:
    tests={}
    for name in ("-I -B","-I -O -B","-I -B -W error"):
        r=subprocess.run([sys.executable,*name.split(),str(file),"--self-test"],capture_output=True,text=True,check=True)
        if r.stderr or json.loads(r.stdout)["status"]!="PASS":
            raise RuntimeError("R4 stderr or failure")
        tests[name]=json.loads(r.stdout)
    if len({json.dumps(x,sort_keys=True) for x in tests.values()})!=1:
        raise RuntimeError("R4 mode mismatch")
    n=sum(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(file.read_text())))
    if n:
        raise RuntimeError("bare assert")
    receipt={"modes":tests,"bare_asserts":n,"stderr_bytes":0,"sha256":hashlib.sha256(file.read_bytes()).hexdigest()}
    (root/"r4.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt)
