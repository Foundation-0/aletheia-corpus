import hashlib
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SEED = 2400


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
 

def sign(a, b):
    if len(a) != len(b) or not a or not all(map(math.isfinite, [*a, *b])):
        raise ValueError("invalid paired sample")
    wins = sum(x < y for x, y in zip(a, b))
    losses = sum(x > y for x, y in zip(a, b))
    n = wins + losses
    p = min(1., 2 * sum(math.comb(n, i) for i in range(min(wins, losses)+1)) / (1 << n))
    return dict(wins=wins, losses=losses, ties=len(a)-n, p=p,
                gain=1-math.exp((math.fsum(a)-math.fsum(b))/len(a)))


def compare(data, pairs):
    rows = {a+"/"+b: sign(data[a]["nll"], data[b]["nll"]) for a,b in pairs}
    floor = 0.
    for i, row in enumerate(sorted(rows.values(), key=lambda r:r["p"])):
        floor = max(floor, min(1., (len(rows)-i)*row["p"]))
        row["holm"] = floor
    return rows


ISLANDS = {3:(0,21,22), 5:(0,6,10,21,22)}
BATCHES = (1,4,8,32)


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)
