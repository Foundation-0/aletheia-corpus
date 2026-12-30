"""CPU-only provenance, exact modal identities and reproducible JSON."""

import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT.parent / "astra06_braid23_lfm3_gpu/plans/sources.json"
GUARD = (
    Path.home()
    / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
)
SEEDS = [16007, 16033, 16061]
WAVES = ["BlockBase", "DilatedDiff", "DilatedInertial", "DilatedUnderdamped"]
GYROS = ["Base", "Fixed", "Adaptive", "WrongSign"]
STEPS = 512
TIMES = (64, 128, 256)
EPS = 1e-4
LIMIT = 6.8 * 2**30
C = 0.325


def need(condition, message):
    if not condition:
        raise ValueError(str(message))


def filehash(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def encode(x):
    return json.dumps(
        x, sort_keys=True, allow_nan=False, separators=(",", ":")
    ).encode()


def digest(x):
    return hashlib.sha256(encode(x)).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write(path, x, pretty=False):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as f:
        f.write(
            (
                json.dumps(x, sort_keys=True, allow_nan=False, indent=2).encode()
                if pretty
                else encode(x)
            )
            + b"\n"
        )
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)


def provenance(check_rows=False):
    need(
        filehash(SOURCES)
        == "d67160dae19da22d9fdb5fb47768f8e19980f840cfac28bcce79785612febd73",
        "ASTRA-6",
    )
    need(
        filehash("windows.json")
        == "87b57eed81478afde3a57d419adba9ac2303e43470d11764d1c86ee1beaa432d",
        "ASTRA-14",
    )
    w = read("windows.json")
    pins = {}
    for item in read(SOURCES)["lineages"]:
        name = item["name"]
        if name not in ("wiki", "python"):
            continue
        for fn, sha in item["files"].items():
            p = Path.home() / fn
            need(filehash(p) == sha, fn)
            pins[fn] = sha
            if check_rows:
                import pyarrow.parquet as pq

                col = "text" if name == "wiki" else "code"
                raw = pq.read_table(p, columns=[col])[col].to_pylist()
                for tag, rows in w.items():
                    if not tag.startswith(name + "_" + p.name.split("-")[0]):
                        continue
                    n = (
                        257
                        if tag.endswith("256")
                        else 129
                        if tag.endswith("128")
                        else 65
                    )
                    for i, j, h in rows:
                        need(
                            len(h) == 2 * n and raw[i].encode()[j : j + n].hex() == h,
                            tag,
                        )
    need(len(pins) == 6, "six splits")
    return pins


def sealed():
    plan = read("PREREGISTRATION.json")
    seal = filehash("PREREGISTRATION.json")
    need(
        Path("PREREGISTRATION.sha256").read_text() == seal + "  PREREGISTRATION.json\n",
        "broken seal",
    )
    for p, h in plan["files"].items():
        need(filehash(p) == h, p)
    need(
        plan["host_guard"] == filehash(GUARD) and plan["sources"] == provenance(),
        "inputs",
    )
    return plan, seal


def fraction_law():
    # Pairs (x,y) denote x+y sqrt(D), even for nonsquare rational D.
    count = 0
    for a in map(F, ("0.95", "1", "1.05", "7/3")):
        for c in map(F, ("1/10", "13/40", "1", "9/4")):
            for b in map(
                F,
                (
                    "-5/2",
                    "-1",
                    "-19/100",
                    "-1/1000000",
                    "0",
                    "1/1000000",
                    "19/100",
                    "3/5",
                    "1",
                    "5/2",
                ),
            ):
                q = c * c * (a * a + b * b)
                D = a * a + b * b * (1 + q) / q
                if b == 0:
                    need(q > 0 and D == a * a, "zero limit")
                    continue

                def add(u, v):
                    return (u[0] + v[0], u[1] + v[1])

                def mul(u, v):
                    return (u[0] * v[0] + D * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

                def scale(t, u):
                    return (t * u[0], t * u[1])

                def pos(u):
                    x, y = u
                    if y >= 0:
                        return x > 0 or (x <= 0 and D * y * y > x * x)
                    return x > 0 and x * x > D * y * y

                g = (a / b, -1 / b)
                g2 = mul(g, g)
                U = add((1 + q, 0), scale(q, g2))
                A = add((a, 0), scale(-b, g))
                need(A == (0, 1) and pos(A) and pos(scale(-b, g)), "root sign")
                need(mul(g, (a, 1)) == (-b * (1 + q) / q, 0), "rationalization")
                need(
                    add(scale(2 * q, mul(g, A)), scale(b, U)) == (0, 0), "stationarity"
                )
                gap = add(scale(1 + q, A), scale(-a, U))
                need(gap == scale(q, mul(A, g2)) and pos(gap), "strict improvement")
                for z in map(F, ("-2", "-1/3", "0", "2")):
                    delta = add((z, 0), scale(-1, g))
                    left = add(scale(1 + q + q * z * z, A), scale(b * z - a, U))
                    need(left == scale(q, mul(A, mul(delta, delta))), "global optimum")
                    need(
                        (1 + c * (a - b * z)) ** 2 + c * c * (b + a * z) ** 2
                        == 1 + 2 * c * (a - b * z) + (1 + z * z) * q,
                        "Cayley",
                    )
                count += 1
    return dict(nonzero=count, zero=16)


def integrate(trace, tokens):
    need(
        type(tokens) is int and tokens > 0 and len(trace) >= 20, "sample or token count"
    )
    need(
        all(
            len(x) == 3 and all(type(v) is int and v > 0 for v in x) and x[2] < LIMIT
            for x in trace
        ),
        "NVML sample",
    )
    need(all(x[0] < y[0] for x, y in zip(trace, trace[1:])), "NVML clock")
    s = (trace[-1][0] - trace[0][0]) / 1e9
    hz = (len(trace) - 1) / s
    need(s >= 0.25 and 70 <= hz <= 140, "NVML duration or frequency")
    j = sum((y[0] - x[0]) * (y[1] + x[1]) for x, y in zip(trace, trace[1:])) / 2e12
    return dict(
        tokens=tokens,
        wall_s=s,
        samples=len(trace),
        sample_hz=hz,
        nvml_avg_power_w=j / s,
        energy_j_per_tok=j / tokens,
        energy_tok_per_j=tokens / j,
        energy_wh_run=j / 3600,
    )
