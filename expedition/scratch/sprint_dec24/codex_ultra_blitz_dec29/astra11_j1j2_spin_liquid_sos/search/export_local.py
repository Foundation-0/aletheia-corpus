import sys, json, subprocess, hashlib
from pathlib import Path
from array import array

sys.path.insert(0, ".")
import verify_handoff as C

c = json.loads(Path("work/local16.json").read_text())
edges = C.cluster_edges(16, c["coeff"], c["den"], c["s"])
bs = list(C.spaces(16))
C.audit_basis(16, 8, bs)
c["records"] = {}
for idx, (sig, vs) in enumerate(bs):
    n = len(vs)
    rows = C.block(vs, edges, c["shift"])
    X = array("q", (r.get(j, 0) for i, r in enumerate(rows) for j in range(i + 1)))
    raw = subprocess.check_output(["work/factor", str(n), "1"], input=X.tobytes())
    key = "local" + str(idx)
    Path("certificate/" + key + ".bin").write_bytes(raw)
    c["records"][key] = {
        "n": n,
        "sector": list(sig),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }
    print(key, n, flush=True)
Path("work/right.json").write_text(json.dumps(c, indent=2) + "\n")
