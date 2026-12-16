from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import json
import sys
from copy import deepcopy
script=Path("verify_fs06_trifference_t8.py")
orig=json.loads(Path("FS06_TRIFFERENCE_T8_CERT.json").read_text())
tests={}
for label in ("word","branch","coefficient","dual"):
    j=deepcopy(orig)
    if label=="word":
        j["witnesses"][7][1]=j["witnesses"][7][0]
    if label=="branch":
        del j["refutation"]["profiles"]["133313331"]
    if label=="coefficient":
        j["moment"]["leading"]="2"
    if label=="dual":
        j["pair_information"]["lp8"]["dual"][0]="0"
    tests[label]=json.dumps(j,indent=2,sort_keys=True)+"\n"
with TemporaryDirectory() as d:
    root=Path(d)
    (root/"verify_check.py").write_bytes(script.read_bytes())
    for name,content in tests.items():
        (root/"CHECK_CERT.json").write_text(content)
        proc=subprocess.run([sys.executable,"-I","-B",str(root/"verify_check.py")],capture_output=True,text=True)
        if proc.returncode==0 or "ValueError: certificate mismatch" not in proc.stderr:
            raise ValueError((name,proc.stderr[-200:]))
        print("REJECT",name,flush=True)
