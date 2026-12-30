"""Emit one set of untrusted Cholesky proposals per frozen rational cluster."""

import sys

sys.path.insert(0, ".")
import triangular as T
from assembly import assemble
import json, subprocess
from pathlib import Path
from hashlib import sha256
from multiprocessing import get_context


def job(i):
    vs = bs[i]
    n = len(vs)
    values = assemble(vs, E, c["g16"], c["b"])
    raw = subprocess.check_output(["work/factor", str(n)], input=values)
    label = f"g{c['g16']}_s{i}.bin"
    path = Path("certificate") / label
    path.write_bytes(raw)
    print(label, n, len(raw), flush=True)
    return dict(
        sector=T.SIGNS[i], n=n, basis=T.basis_hash(vs), sha256=sha256(raw).hexdigest()
    )


if __name__ == "__main__":
    T.need(sys.byteorder == "little", "export on little-endian machine")
    bs = T.spaces()
    for fn in sys.argv[1:]:
        c = json.loads(Path(fn).read_text())
        E = T.unpack_terms(c["terms"])
        c["displacements"] = T.conservation(E, c["g16"])
        with get_context("fork").Pool(4) as pool:
            c["blocks"] = pool.map(job, range(len(bs)), chunksize=1)
        Path(f"work/case{c['g16']}.json").write_text(
            json.dumps(c, separators=(",", ":")) + "\n"
        )
