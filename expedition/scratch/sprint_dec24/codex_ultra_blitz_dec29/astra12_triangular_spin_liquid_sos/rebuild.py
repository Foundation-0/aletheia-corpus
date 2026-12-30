"""Regenerate and authenticate the binary factors from the lightweight release."""

import os
import subprocess
import sys
from pathlib import Path
from multiprocessing import get_context

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "search"))
import verify_triangular_exact as V
from assembly import assemble
from triangular import spaces, need


def job(key):
    g, i = key
    c = data["cases"][g]
    rec = c["blocks"][i]
    p = V.CERT / f"g{g}_s{i}.bin"
    existed = p.exists()
    check_all = sys.argv[1:] == ["--test"]
    if existed and not check_all:
        V.check_blob(p.read_bytes(), rec)
        return "present " + p.name
    values = assemble(bs[i], E[g], g, c["b"])
    raw = subprocess.check_output(["work/factor", str(len(bs[i]))], input=values)
    V.check_blob(raw, rec)
    if check_all:
        need(p.read_bytes() == raw, "rebuilt byte mismatch")
        return "matched " + p.name
    with p.open("xb") as f:
        f.write(raw)
    return "created " + p.name


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--test"]), "usage: rebuild.py [--test]")
    need(sys.byteorder == "little", "little endian build helper")
    os.chdir(ROOT)
    os.environ.update(
        CUDA_VISIBLE_DEVICES="",
        OMP_NUM_THREADS="4",
        OPENBLAS_NUM_THREADS="4",
        MKL_NUM_THREADS="4",
        TMPDIR=str(ROOT / "work"),
    )
    Path("work").mkdir(exist_ok=True)
    data = V.header(
        (V.CERT / "meta.json").read_bytes(),
        (ROOT / "CERTIFICATE_SHA256SUMS").read_bytes(),
    )
    bs = spaces()
    E = V.validate(data, bs)
    for name in ("assemble", "factor"):
        subprocess.run(
            ["g++", "-O3", "-std=c++17", f"search/{name}.cpp", "-o", f"work/{name}"],
            check=True,
        )
    with get_context("fork").Pool(4) as pool:
        for line in pool.imap(job, [(g, i) for g in V.G for i in range(8)]):
            print(line, flush=True)
    print("PASS 32 binary commitments")
