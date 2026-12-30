import sys

sys.path.insert(0, ".")
import triangular as T
from pathlib import Path
from hashlib import sha256
import json

cases = [json.loads(Path(f"work/case{g}.json").read_text()) for g in range(4)]
b = [c["b"] for c in cases]
lines = [[16 * (y - x), x - i * (y - x)] for i, (x, y) in enumerate(zip(b, b[1:]))]
meta = dict(
    format="triangular-1",
    L0=T.L0,
    den=T.DEN,
    shift_bits=T.SHIFT_BITS,
    sites=T.SITES,
    cases=cases,
    chords=lines,
)
raw = (json.dumps(meta, separators=(",", ":")) + "\n").encode("ascii")
Path("certificate/meta.json").write_bytes(raw)
h = sha256(raw).hexdigest()
Path("claims.py").write_text(f'CLAIMS = {tuple(b)}\nMETA_SHA = "{h}"\n')
import verify_triangular_exact as V

Path("CERTIFICATE_SHA256SUMS").write_bytes(V.manifest(meta, h))
print(b, lines, h)
V.validate(V.read_json(raw), T.spaces())
