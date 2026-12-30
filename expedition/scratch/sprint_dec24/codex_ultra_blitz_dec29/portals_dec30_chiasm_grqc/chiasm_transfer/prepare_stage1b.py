"""Prepare a NEW, reproducible ASTRA-61 harness copy with unchanged evaluation seals."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / "kernels103_graph_intelligence" / "stage1_harness"


def prepare(dest, matched=False, control=False):
    if dest.exists():
        raise ValueError("destination must be new")
    for line in (SRC / "SHA256SUMS").read_text().splitlines():
        h, file = line.split(maxsplit=1)
        if hashlib.sha256((SRC/file).read_bytes()).hexdigest() != h:
            raise ValueError("stage1_harness input " + file)
    shutil.copytree(SRC, dest)
    (dest / "SHA256SUMS").rename(dest / "SHA256SUMS.original")
    def patch(file):
        subprocess.run(["patch", "--batch", "--fuzz=0", "--quiet", "-p1", "-i", str(HERE/file)],
                       cwd=dest, check=True)
    if not control:
        shutil.copyfile(HERE/"stage1b_gate.py", dest/"stage1b_gate.py")
        patch("stage1b.patch")
    seal = dest/"fixtures/splits.json"
    old = json.loads(seal.read_bytes())
    if matched:
        patch("matched_training.patch")
    new = json.loads(subprocess.check_output([sys.executable, "-I", "-B", "benchmark_gen.py"], cwd=dest))
    if set(new) != set(old) or any(new[s][k] != old[s][k] for s in new for k in ("evaluation", "annotations")):
        raise ValueError("changed evaluation or labels")
    if matched:
        expected = json.loads((HERE/"MATCHED_SPLITS.json").read_bytes())
        if new != expected:
            raise ValueError("unexpected matched stream")
        shutil.copyfile(HERE/"MATCHED_SPLITS.json", seal)
    elif new != old:
        raise ValueError("original training mismatch")
    files = sorted(f for f in dest.rglob("*") if f.is_file())
    (dest/"SHA256SUMS").write_text("".join(
        hashlib.sha256(f.read_bytes()).hexdigest()+"  "+str(f.relative_to(dest))+"\n" for f in files))
    return new


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--matched", action="store_true", help="five matched training rows per block in all arms")
    parser.add_argument("--control", action="store_true", help="retain the ASTRA-61 clause-only gate")
    options = parser.parse_args()
    print(json.dumps(prepare(options.destination, options.matched, options.control), indent=2))
