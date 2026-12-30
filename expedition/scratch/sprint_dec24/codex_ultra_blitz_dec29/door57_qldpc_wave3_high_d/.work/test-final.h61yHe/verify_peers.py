"""Independently compute both sector minima for every matched audit peer."""

from css_io import cert, read
import json
from pathlib import Path

for path in sorted(Path("results/peers").glob("*.json")):
    p = json.loads(path.read_text())
    if p["exit_code"] or not p["decision"].startswith("credible"):
        raise ValueError(path)
    for old in p["peers"]:
        peer = Path(old).stem
        d = read(peer)
        a = cert(d["n"], d["checks"])
        if a["d"] != d["distance"]["d"]:
            raise ValueError(peer)
        print(
            json.dumps(
                {"slug": path.stem, "peer": peer, "peer_minima": a}, sort_keys=True
            ),
            flush=True,
        )
