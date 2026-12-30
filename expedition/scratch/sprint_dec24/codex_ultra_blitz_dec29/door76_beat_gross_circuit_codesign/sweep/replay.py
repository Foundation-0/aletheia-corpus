"""Replay the candidate screens in an isolated subdirectory and compare exact bytes."""
import csv
import hashlib
import io
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
ARCHIVE = SOURCE.parent / "results" / "sweep"

def compare(output, name):
    reference = (ARCHIVE / name).read_bytes()
    if output != reference:
        raise ValueError("screen replay differs in " + name)
    print(name, hashlib.sha256(output).hexdigest(), flush=True)

def lines(rows):
    return "".join(",".join(r)+"\n" for r in rows).encode()

def replay(path):
    env=dict(os.environ, TMPDIR=str(path))
    def run(args, data=b""):
        return subprocess.run(args, input=data, cwd=path, env=env, capture_output=True,
                              check=True)
    here = path / "results" / "sweep"
    here.mkdir(parents=True)
    for name in ("search", "refine", "hooks", "timed"):
        run([os.environ.get("CXX","c++"), "-std=c++17", "-march=native", "-O3",
             SOURCE / (name+".cpp"), "-o", path / name])
    tables=[]
    for i in range(3):
        result=run([path / "search",str(i)])
        compare(result.stderr,f"coverage{i}.csv")
        compare(result.stdout,f"candidates{i}.csv")
        tables.append(result.stdout)
    filtered=run([path / "refine"], b"".join(tables)).stdout
    compare(filtered,"filtered.csv")
    run([sys.executable,"-I","-B",SOURCE / "orders.py"])
    compare((here / "orders.csv").read_bytes(),"orders.csv")
    compare(run([sys.executable,"-I","-B",SOURCE / "count126.py"]).stdout,"supports126.csv")
    compare(run([sys.executable,"-I","-B",SOURCE / "prior126.py"]).stdout,"prior126.json")
    compare(run([sys.executable,"-I","-B",SOURCE / "count180.py"]).stdout,"supports180.csv")
    candidates=list(csv.reader(io.StringIO(filtered.decode())))[1:]
    selected=(ARCHIVE / "selected.csv").read_bytes()
    (here / "selected.csv").write_bytes(selected)
    extra=(ARCHIVE / "extra.csv").read_bytes()
    (here / "extra.csv").write_bytes(extra)
    run([sys.executable,"-I","-B",SOURCE / "export.py"])
    for name in sorted(here.glob("*.json")):
        compare(name.read_bytes(),name.name)
    chosen=list(csv.reader(io.StringIO(selected.decode())))[1:]
    chosen.extend(list(csv.reader(io.StringIO(extra.decode())))[1:])
    projected126=[]
    header=None
    for row in chosen:
        if row[:14] not in candidates:
            raise ValueError("unknown selection")
        p=row[15]
        test=[r for r in candidates if r[:3]==row[:3]] if row[0]=="126" else [row[:14]]
        schedules=run([path / "hooks",p,p],lines(test)).stdout
        records=list(csv.reader(io.StringIO(schedules.decode())))
        header=records[0]
        if row not in records:
            raise ValueError("projected distance screen failed")
        print("projected",row[:3],p,len(records)-1,flush=True)
        if row[0]=="126":
            projected126=records[1:]
        if row[:2]==["180","12"]:
            cap="11" if row[6]=="11" else "10"
            compare_row=run([path / "timed",cap],lines([row])).stdout
            if compare_row!=lines([row]):
                raise ValueError("metacyclic readout test")
    survivors=run([path / "timed","8"],lines(projected126)).stdout
    timed=run([path / "timed","9"],survivors).stdout
    compare(lines([header])+timed,"detected126.csv")
    print("no readout solution through cost 8",len(survivors.splitlines()))
    print("no readout solution through cost 9",len(timed.splitlines()))

if __name__ == "__main__":
    with TemporaryDirectory(dir=SOURCE) as folder:
        replay(Path(folder))
