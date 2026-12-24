import hashlib
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
V5 = ROOT.parent / "gpu_async_hardware_mcp"
HAND = (0, 26, 27)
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


def gate_b(err, rows, speed, energy_ratio):
    return dict(exact=err == 0, quality=rows["q2/ternary"]["gain"] >= .2,
                islands=rows["q2/all"]["gain"] > 0, rotation=rows["q2/rtn"]["gain"] > 0,
                speed=speed >= 1.45, energy=0 < energy_ratio < 1)
