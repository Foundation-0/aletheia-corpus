"""Build a portable release from completed captures, without opening the GPU."""
import hashlib
import json
from pathlib import Path
import sys

base=Path(__file__).resolve().parent
root=base / "deliverable"
sys.path.insert(0,str(root / "src"))
from report import report
from replay import summary
from plot import render


def write_manifest():
    rows=[]
    for name in sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()):
        if name=="SHA256SUMS":
            continue
        path=root / name
        if path.is_symlink() or path.suffix in {".log",".pyc",".so",".o"}:
            raise ValueError(name)
        rows.append(hashlib.sha256(path.read_bytes()).hexdigest()+"  "+name+"\n")
    (root/"SHA256SUMS").write_text("".join(rows))


if __name__=="__main__":
    encoded=json.dumps(summary(),indent=2,sort_keys=True,allow_nan=False)+"\n"
    data=json.loads(encoded)
    page,_=report(data)
    (root/"results/summary.json").write_text(encoded)
    (root/"results/pareto.svg").write_text(render(data["language"]))
    (root/"RESULTS.md").write_text(page)
    write_manifest()
    print(hashlib.sha256(encoded.encode()).hexdigest())
