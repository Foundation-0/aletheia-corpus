import sys, json
from pathlib import Path

sys.path.insert(0, ".")
import verify_j1j2_exact as v


def get(key):
    return json.loads(Path("work/" + key + ".json").read_text())


c = dict(
    format="ASTRA11-1",
    L0=v.L0,
    half_shape=[3, 6],
    bits=[34, 46, 30, 112],
    stencil=v.STENCIL,
    basis=v.basis_info(v.ang.prepare()),
    cases={k: list(t) for k, t in v.core.CASES.items()},
    records={k: get(k) for k in v.core.CASES},
    local=get("right"),
)
c["points"] = v.endpoints(c["local"])
c["chords"] = v.chords(c["points"])
v.semantic(c)
base = Path("certificate")
raw = json.dumps(c, sort_keys=True, indent=2).encode() + b"\n"
(base / "meta.json").write_bytes(raw)
h = {k: r["sha256"] for k, r in v.inventory(c).items()}
h["meta.json"] = v.hashhex(raw)
(base / "CERTIFICATE_SHA256SUMS").write_text(
    "".join(h[k] + "  " + k + "\n" for k in sorted(h))
)
print(v.audit(base)[1], c["points"], c["chords"])
