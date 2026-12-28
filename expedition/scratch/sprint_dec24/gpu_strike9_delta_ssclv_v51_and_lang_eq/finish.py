"""Run all CPU gates and record digests for the local receipt."""
import hashlib
import json
from pathlib import Path
import subprocess
import os

root=Path("deliverable")
def check(*args,cwd=None):
    return subprocess.check_output(args,cwd=cwd,env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1"))

def digest(b):
    return hashlib.sha256(b).hexdigest()

def main():
    checks={}
    for mode,flags in [("plain",["-I","-B"]),("optimized",["-I","-O","-B"]),("warnings",["-I","-B","-W","error"])]:
        record={}
        for script in ("report.py","verify.py"):
            result=check("python3",*flags,script)
            record[script]=result.decode().strip()
        record["manifest"]=digest((root/"SHA256SUMS").read_bytes())
        record["page"]=digest((root/"RESULTS.md").read_bytes())
        record["plot"]=digest((root/"results/pareto.svg").read_bytes())
        checks[mode]=record
        print(mode,record,flush=True)
    if not checks["plain"]==checks["optimized"]==checks["warnings"]:
        raise ValueError("mode mismatch")
    gate=check("python3","-I","-B",str(Path("../../../scripts/verify_apros_gate.py").resolve()),"deliverable/README.md","deliverable/RESULTS.md","--dupes","--strict")
    print(gate.decode(),flush=True)
    out=check("./reproduce_cpu.sh",cwd=root)
    if out!=(root/"results/summary.json").read_bytes() or digest(out)!=checks["plain"]["report.py"]:
        raise ValueError("CPU output mismatch")
    ok=check("sha256sum","-c","SHA256SUMS",cwd=root).decode().splitlines()
    check("sha256sum","-c","--status","SHA256SUMS",cwd=root)
    if not all(line.endswith(": OK") for line in ok):
        raise ValueError("checksum error")
    checks.update(count=len(ok),cpu=digest(out),script=digest((root/"reproduce_cpu.sh").read_bytes()),apros=gate.decode(),size=sum(p.stat().st_size for p in root.rglob("*") if p.is_file()))
    print("verified",len(ok),"files",checks["size"],"bytes",checks["cpu"])
    Path("checks.json").write_text(json.dumps(checks,indent=2)+"\n")

if __name__=="__main__":
    main()
