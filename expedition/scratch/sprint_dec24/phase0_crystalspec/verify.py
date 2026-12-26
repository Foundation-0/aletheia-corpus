"""Isolated CPU-only replay, including the Triton interpreter."""

import ast
import json
import os
from pathlib import Path
import random
import struct
import sys

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT.parent / "gpu_async_hardware_mcp")]
os.environ.update(CUDA_VISIBLE_DEVICES="", TRITON_INTERPRET="1")
faults = []


def need(test, message):
    if not test:
        raise RuntimeError(message)


def inject(error, message, fn, *args):
    try:
        fn(*args)
    except error as exc:
        need(type(exc) is error and str(exc) == message, "incorrect exception")
        faults.append(message)
        return
    raise RuntimeError("undetected " + message)


def half_bits(c):
    raw = struct.pack("<H", 0x6400 | (c << 1))
    x = struct.unpack("<e", raw)[0]
    need(x == 1024 + 2 * c, "half mantissa")
    return struct.pack("<e", x - 1027.0)


for c, q in enumerate((-3, -1, 1, 3)):
    need(half_bits(c) == struct.pack("<e", q), "half subtraction")

import torch
import kernels as k

torch.set_num_threads(1)
torch.manual_seed(2400)
random.seed(2400)
for p in ROOT.glob("*.py"):
    need(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(p.read_text()))), p.name)
probe = k.probe("cpu")
c = torch.randint(4, (256, 256), dtype=torch.uint8)
p = k.pack(c)
need(torch.equal(k.unpack(p), c), "pack")
need(p[0, 0].item() == sum(int(v) << (2 * i) for i, v in enumerate(c[0, :16])), "order")
inject(ValueError, "Q2 geometry", k.pack, c[:, :-1])
inject(ValueError, "Q2 range", k.pack, c + 1)
for i in range(16):
    y = (2 * c.float() - 3).half()
    y[0, i] *= -1
    inject(RuntimeError, "Q2 lane mismatch", k.check_levels, y, c)
s = torch.randint(1, 5, (2, 256)).half() / 16
w = (2 * c.float() - 3) * s.repeat_interleave(128, 0)
for b in (1, 4, 8, 32):
    x = torch.randint(-4, 5, (b, 256)).half()
    need(torch.equal(k.linear(x, (p, s)), (x.float() @ w).half()), "GEMV")
inject(ValueError, "projection geometry", k.linear, x[:, :-1], (p, s))
a = torch.randint(-16, 17, (1, 128)).float() / 4
r = torch.eye(128) + torch.diag(torch.ones(127) * 0.5, diagonal=1)
q = torch.empty_like(a, dtype=torch.uint8)
e = torch.empty_like(a)
k._feedback[(1,)](a, r, torch.ones(1).half(), q, e, 128, num_warps=1)
for i in range(128):
    v = a[0, i].item()
    code = sum(v >= level for level in (-2, 0, 2))
    err = v - (2 * code - 3)
    need(int(q[0, i]) == code and float(e[0, i]) == err, "serial feedback")
    a -= err * r[i]
need(not torch.cuda.is_initialized(), "CPU only")
from logic import compare, gate_b, sign
from bench import integrate

need(integrate([(0, 0, 20), (10**9, 0, 40)], 0, 10**9) == 30, "joules")
inject(RuntimeError, "NVML coverage", integrate, [(0, 0, 20), (99, 0, 40)], 0, 100)
inject(ValueError, "invalid paired sample", sign, [1], [1, 2])
inject(ValueError, "invalid paired sample", sign, [float("nan")], [1])
need(sign([1] * 8, [2] * 8)["p"] == 1 / 128 and sign([1], [1])["p"] == 1, "exact p")
rows = compare(
    {
        key: dict(nll=[value] * 8)
        for key, value in zip(("q2", "ternary", "all", "rtn"), (1, 2, 3, 4))
    },
    [("q2", key) for key in ("ternary", "all", "rtn")],
)
need(rows["q2/ternary"]["holm"] == 3 / 128, "Holm")
need(all(gate_b(0, rows, 1.45, 0.99).values()), "boundary")
for err, speed, energy, reason in [
    (1, 2, 0.9, "exact"),
    (0, 1.449, 0.9, "speed"),
    (0, 2, 1, "energy"),
]:
    need([k for k, v in gate_b(err, rows, speed, energy).items() if not v] == [reason], reason)
    faults.append(reason)
need(not torch.cuda.is_initialized(), "CPU only")
from itertools import combinations
import search

u = [(i + 1) / 256 for i in range(28)]
j = {(i, h): u[i] + u[h] for i, h in combinations(range(28), 2)}
j[1, 2] += 0.25
effects = search.effects(u, j)
need(effects[1, 2] == 0.25 and sum(effects.values()) == 0.25, "interaction")
inject(ValueError, "incomplete KL grid", search.effects, u, dict(list(j.items())[1:]))
inject(ValueError, "incomplete KL grid", search.effects, u, dict(j) | {(1, 2): float("nan")})
good, bad = search.design(u)
need(len(good) == len(bad) and not set(good) & set(bad), "null design")
need(search.collapse(0.05, 0.025), "decoy boundary")
for a, b in [(0.049, 0.0), (0.05, 0.02501), (float("inf"), 0)]:
    need(not search.collapse(a, b), "decoy fail open")
    faults.append("decoy")
obj = search.Objective(u, effects)
inject(ValueError, "invalid pins", search.bees, obj, 2, [0, 26, 27])
x = frozenset((0, 1, 2))
need(obj.gain(x) / obj.unit == sum(u[:3]) + 0.25, "double counted interaction")
blame = obj.blame(x, {0})
need(len(blame) == 50 and blame[1, 27] / obj.unit == u[27] - u[1], "swap blame")
res = search.select(u, effects)
for size in (3, 5):
    for method in ("pinned", "first", "free"):
        row = res[size][method]
        need(
            set(row["pins"]) <= set(row["layers"]) and len(set(row["layers"])) == size, "pin drift"
        )
        need(row["gap"] == 0, "missed synthetic optimum")
need(res[3]["free"]["count"] == 3276 and res[5]["free"]["count"] == 98280, "enumeration")
wall = {s: 1.0 for s in ("hand", "greedy3", "greedy5")}
tests = {}
for size in ("3", "5"):
    for method in ("first", "free", "pinned"):
        name = method + size
        wall[name] = 1.0
        for target in ("hand", "greedy" + size):
            tests[name + "/" + target] = dict(gain=0.05, holm=0.009, p=0.009)
need(search.verdict(tests, wall, True)["verdict"] == "PASS", "wall boundary")
need(search.verdict(tests, wall, False)["verdict"] == "KILL", "decoy override")
for field, value in [("gain", 0.0499), ("p", 0.01), ("holm", 0.01)]:
    wrong = {k: r | {field: value} for k, r in tests.items()}
    need(search.verdict(wrong, wall, True)["verdict"] == "KILL", field)
    faults.append(field)
need(search.verdict(tests, wall | {"hand": 0.999}, True)["verdict"] == "KILL", "wall")
faults.extend(["decoy override", "wall"])
need(not torch.cuda.is_initialized(), "CPU only")
print(json.dumps(dict(probe=probe, faults=faults, seed=2400, search=res), sort_keys=True))
