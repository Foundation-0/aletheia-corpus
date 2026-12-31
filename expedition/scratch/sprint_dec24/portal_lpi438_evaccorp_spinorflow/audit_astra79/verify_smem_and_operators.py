#!/usr/bin/env python3
"""ASTRA-79. Independent integer and rational witnesses. No vendor imports."""
import json
import re
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "repo"
KIB = 1 << 10
MIB = KIB**2
LIMIT = 99 * KIB
CACHES = (32 * MIB, 72 * MIB)
DOC = "docs/COMPILER_SCALE_REVIEW.md"
FUSION = "reports/ptx_fusion_bench_v2.json"
BEST = "reports/best_config_chess_64k_w1.json"
PIN = {
    DOC: "5556d549dacf3a31f2eacf362acaebd757a0f83375da397df4037690cda0c762",
    "include/spinorflow/mobius_fused_ptx.cuh":
        "fb3ca2098faf913e102bb6255d8db4f20e24eee470d3e81989fe88036887e50b",
    "include/spinorflow/ir.h":
        "e977d82f87656d8e7e299e62da57b9e7647faa91247f9ed3a48d3e7d6a32da65",
    BEST: "69d1d6d4b15aafd695a792d8eebd4c33c81eeece658a007fe2c1ded8554ef2b7",
    FUSION: "a2509adabbb0dc1e0b4e900f3833f9e8d13525efa6b3653aa62248ea508659df",
}


class Finding(ValueError):
    """Stable identifiers let the fault campaign separate causes from crashes."""


def require(truth, name):
    if not truth:
        raise Finding(name)


def check_inputs():
    for path, digest in PIN.items():
        require(sha256((ROOT / path).read_bytes()).hexdigest() == digest, "input." + path)


@dataclass(frozen=True)
class Shape:
    n: int
    d: int
    h: int
    width: int
    ff: int
    depth: int
    m: int
    channels: int
    squeeze: int
    sphere: bool = False
    aux: int = 16


# Host observations from the isolated layout and planner probe, off/on.
# Only data are retained. The final five pairs are counterfactual allocations.
HOST = (
    (16224, 33072, 35024), (26368, 49696, 52288), (28496, 55120, 58192),
    (38528, 73376, 77248), (44112, 75856, 75856), (56400, 98384, 98384),
    (74832, 141392, 141392), (168208, 389392, 396304), (397328, 794640, 802832),
    (4735040, 11042880, 11042880), (100728896, 218234944, 218234944),
)


def quantity(cell):
    num, unit = re.search(r"([0-9.]+) ([KMG]iB)", cell).groups()
    scale = {"KiB": KIB, "MiB": MIB, "GiB": MIB * KIB}[unit]
    return Q(num) * scale, Q(scale, 10 ** len(num.partition(".")[2]))


def cases():
    lines = (ROOT / DOC).read_text().splitlines()[42:53]
    channels = (4, 4, 18, 3, 18, 18, 18, 4, 4, 16, 16)
    ranks = (12, 16, 16, 16, 24, 32, 32, 24, 32, 0, 0)
    for line, c, r in zip(lines, channels, ranks, strict=True):
        fields = line.split("|")
        x = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", fields[2])}
        shape = Shape(x["N"], x["D"], x["H"], x["dh"], x["ff"], x["L"], x.get("M", 0), c, r)
        yield shape, quantity(fields[3])[0], *quantity(fields[4])


def pad(n, unit=16):
    return n + (-n % unit)


def memory(s, loxo):
    """Liveness sets. Each tuple is a simultaneous set of byte extents."""
    n, d, m = s.n, s.d, s.m
    chunk = 4 if s.h % 4 == 0 and s.h > 4 else s.h
    cols = chunk * s.width
    state = 4 * n * d
    anchor = 2 * n * d if s.sphere else 0
    anchor_out = anchor if d >= 144 or (n >= 81 and d >= 96) else 0
    macro = 4 * m * d
    macro_out = macro if d >= 144 else 0
    plane = 2 * n * pad(d)
    lane = plane + 16 * n
    projection = 2 * (pad(cols) + 8)
    fixed = (state, anchor - anchor_out, macro - macro_out, lane, 4 * s.channels)
    phases = {
        "mix": (plane, lane),
        "attention": (plane, 6 * n * cols, 8 * n * chunk * int(loxo),
                      projection * n * int(chunk != s.h)),
        "feed": (2 * n * (pad(s.ff) + 8),),
        "gates": (plane, 16 * d + 4 * s.squeeze),
        "input": (s.channels * n,),
        "read": (macro_out, 12 * d + 4 * max(1, s.aux)),
        "coarse": (macro_out, 2 * m * pad(d), 6 * m * cols, m * projection),
    }
    live = {k: sum(map(pad, v)) for k, v in phases.items()}
    base = sum(map(pad, fixed))
    # Evaluate the publication separately, without the aligned arena.
    paper = sum(fixed[:-1]) + max(sum(phases[k]) for k in ("mix", "attention", "feed"))
    return dict(base=base, total=base + max(live.values()), equation=paper,
                live=live, macro_out=macro_out, anchor_out=anchor_out,
                aligned_gap=pad(fixed[-1]), prefix_pad=base - sum(fixed))


def route(smem, depth, weights, cache):
    if weights > 4 * cache:
        return "C"
    return "A" if depth == 1 and smem <= LIMIT else "B"


def check_layout():
    results = []
    for i, ((s, weights, shown, resolution), observed) in enumerate(zip(cases(), HOST, strict=True)):
        pair = []
        for j in (0, 1):
            x = memory(s, j)
            require(x["base"] == observed[0], "layout.prefix")
            require(x["total"] == observed[j + 1], "layout.total")
            require(x["macro_out"] == (9216 if i == 5 else 0), "layout.macro")
            require(x["aligned_gap"] == pad(4 * s.channels), "layout.gap")
            # Only row one has additional padding on the winning path.
            require(x["total"] - x["equation"] == x["aligned_gap"] +
                    ((8 + j * 8) if i == 0 else 0), "layout.equation")
            require(x["total"] % 16 == 0 and min(x["live"].values()) >= 0, "layout.align")
            require(x["total"] == x["base"] + max(x["live"].values()), "layout.arena")
            diff = x["total"] - shown
            x.update(delta_bytes=str(diff), rounds=round(Q(x["total"], resolution)) * resolution == shown,
                     regime=[route(x["total"], s.depth, weights, b) for b in CACHES])
            pair.append(x)
        work = 4 * pad(s.n, 8) * (4 * (s.d + s.width * s.h) + 2 * s.ff)
        results.append(dict(line=43+i, displayed_bytes=str(shown), cpu_work=work,
                            whole_weight_fit=[weights <= c for c in CACHES],
                            cpu=1 if s.depth == 1 and weights <= 512*KIB and work <= 256*KIB else 2,
                            off=pair[0], on=pair[1]))
    require(len(results) == 11, "layout.count")
    require([r["off"]["rounds"] for r in results] ==
            [False, True, True, True, True, True] + [False]*5, "layout.round")
    require(not any(r["on"]["rounds"] for r in results[:4] + results[6:]), "layout.round_on")
    require([r["cpu"] for r in results] == [1]*3 + [2]*8, "cpu.policy")
    for i, row in enumerate(results):
        require(row["whole_weight_fit"] == [i < 9]*2, "cache.ladder")
        for mode in ("off", "on"):
            require(row[mode]["regime"] == ["AAAAAABBBBC"[i]]*2, "cache.plan")
    s = list(cases())[5][0]
    for f, expected in [(336, 100432), (337, 102480)]:
        require(memory(replace(s, ff=f), 0)["total"] == expected, "layout.ff_cliff")
    for n, d, size in [(64, 96, 0), (81, 96, 15552), (64, 144, 18432), (81, 48, 0)]:
        a = replace(s, n=n, d=d, m=0, sphere=True)
        require(memory(a, 0)["anchor_out"] == size, "layout.anchor")
    # Test scratch branches that are hidden by the winning table terms.
    require(memory(s, 0)["live"]["coarse"] == 18176, "layout.coarse")
    require(memory(s, 0)["live"]["read"] == 11008, "layout.read")
    require(memory(replace(s, aux=20000), 0)["total"] == 147344, "layout.aux")
    require(memory(replace(s, channels=1024), 0)["live"]["input"] == 65536, "layout.input")
    require(memory(replace(s, squeeze=20000), 0)["live"]["gates"] == 100736, "layout.gates")
    actual4 = Shape(256, 252, 6, 32, 768, 6, 0, 4, 32)
    require(memory(actual4, 1)["total"] == 831504, "layout.preset")
    return results


def intensity(n, d, ff, ticks, batch, bytes_per_weight, common=0):
    """Full-width dense Q,K,V,O and gated FFN, full bidirectional attention."""
    require(all(type(t) is int and t > 0 for t in (n, d, ff, ticks, batch)),
            "ai.shape")
    require(type(bytes_per_weight) in (int, Q) and bytes_per_weight > 0 and
            type(common) in (int, Q) and common >= 0, "ai.bytes")
    parameters = d * (4*d + 3*ff)
    total_work = 2 * ticks * batch * n * (parameters + 2 * n * d)
    footprint = bytes_per_weight * parameters
    tied = Q(total_work, footprint + common)
    separate = Q(total_work, ticks * footprint + common)
    return footprint, tied, separate, Q(tied, separate)


def hierarchy():
    require(LIMIT == 101376 and CACHES == (33554432, 75497472), "cache.profile")
    for cap in CACHES:
        require(route(101376, 1, cap, cap) == "A" and
                route(101377, 1, cap, cap) == "B", "cache.cta")
        require(route(1, 2, 1, cap) == "B", "cache.depth")
        require(route(1, 1, cap+1, cap) == "A", "cache.not_fit")
        require(route(1, 2, 4*cap, cap) == "B" and
                route(1, 1, 4*cap+1, cap) == "C", "cache.policy")
    require([route(1, 2, 160*MIB, b) for b in CACHES] == ["C", "B"], "cache.sku")
    for k, b, w in product((1, 3, 8), (1, 64), (1, 2, Q(1, 2))):
        size, tied, untied, amp = intensity(64, 60, 150, k, b, w)
        require(size == 41400*w, "ai.weights")
        require(tied * size == 6282240*k*b, "ai.flops")
        require(amp == k and tied == k * untied, "ai.gain")
        require(intensity(64, 60, 150, k, b, w, size)[3] == Q(k+1, 2), "ai.common")
    size, tied, untied, amp = intensity(2048, 2048, 8192, 8, 1, 1)
    require(size == 64*MIB and (tied, untied, amp) == (36864, 4608, 8), "ai.large")
    require(intensity(2048, 2048, 8192, 8, 1, 1, 16*MIB)[3] == Q(33,5), "ai.io")
    require([c//size for c in CACHES] == [0, 1], "cache.resident")
    minimum = 4 * 2048**2
    tiled_kv = 2 * 2048 * 32 * 4
    require(minimum > 165 * LIMIT and tiled_kv > 5 * LIMIT, "cache.lower_bound")
    return dict(weight_bytes=size, tied=str(tied), untied=str(untied),
                fp32_state=minimum, fallback_kv=tiled_kv,
                cache_copies=[c//size for c in CACHES],
                with_io_gain=str(intensity(2048, 2048, 8192, 8, 1, 1, 16*MIB)[3]))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sq(x):
    return dot(x, x)


def combine(a, x, b, y):
    return tuple(a*u+b*v for u, v in zip(x, y, strict=True))


def cross(u, v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))


E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def rotate(w, x):
    # Homogeneous quaternion (1,w), without a square root.
    a = sq(w)
    u = combine(1-a, x, 2*dot(w, x), w)
    return combine(Q(1, 1+a), u, Q(2, 1+a), cross(w, x))


def cayley():
    points = list(product((Q(-2, 3), 0, Q(1, 7)), repeat=3)) + [(10**50, 0, 0)]
    for w in points:
        cols = tuple(rotate(w, v) for v in E)
        require(tuple(tuple(dot(a, b) for b in cols) for a in cols) == E, "so3.gram")
        require(dot(cols[0], cross(cols[1], cols[2])) == 1, "so3.det")
        for v, r in zip(E, cols, strict=True):
            require(combine(1, r, -1, cross(w, r)) ==
                    combine(1, v, 1, cross(w, v)), "so3.solve")
    return len(points)


def sphere(x, p):
    # Projective action written as a displacement along p and x.
    gain = 1 + Q(sq(p), 4)
    z = dot(p, x)
    scale = gain**2 - sq(p)
    denom = scale + 2*(sq(p) + gain*z)
    return combine(Q(scale, denom), x, Q(2*(gain+z), denom), p), denom


def gyro(u, v, c):
    # Translation of v by u in the open ball, prior damping already applied.
    t, w = c*sq(u), c*sq(v)
    den = 1 + 2*c*dot(u, v) + t*w
    return combine(1 + Q((1-t)*w, den), u, Q(1-t, den), v), den


def boost_checks():
    unit = [E[0], E[1], (-1, 0, 0), (Q(2,3), Q(1,3), Q(-2,3))]
    fields = [(0, 0, 0), (Q(3,5), 0, 0), (0, Q(-1,3), Q(2,3)), E[0]]
    for x, p in product(unit, fields):
        y, den = sphere(x, p)
        require(sq(y) == 1, "sphere.norm")
        require(den >= Q(1,16), "sphere.minimum")
        require(sphere(y, tuple(-a for a in p))[0] == x, "sphere.inverse")
    require(sphere(unit[2], fields[1])[1] == Q(2401,10000), "sphere.false_bound")
    require(sphere(E[1], E[0])[0] == (Q(40,41), Q(9,41), 0), "sphere.limit")
    require(sphere((0,0,0), (0,0,0))[0] == (0,0,0), "sphere.zero")
    for x, p, c in product(unit, fields, [Q(1,16), Q(1,4)]):
        u = tuple(Q(a, 1+Q(3,20)*c*sq(x)) for a in x)
        y, den = gyro(u, p, c)
        require(den > 0 and (1-c*sq(y))*den == (1-c*sq(u))*(1-c*sq(p)) > 0, "ball.defect")
        require(gyro(u, (0,0,0), c)[0] == u, "ball.origin")
    # Rational parameterization of the squash, c=1/16, axial field.
    t = Q(999,1000)
    v = Q(6,5)*t/(1+t*t)
    raw = Q(4795200,1999)
    require(v*v*(16+Q(25,9)*raw**2) == raw**2, "ball.squash")
    r = Q(0)
    trajectory = []
    for _ in range(8):
        u = r/(1+Q(3,20)*r*r)
        r = (u+v)/(1+u*v)
        trajectory.append((r*r, u*u, (1-u*v)**2))
    r7 = trajectory[6][0]
    _, u8, reverse = trajectory[7]
    require(trajectory[5][0] < Q("0.9178") < r7, "ball.escape")
    require(u8 > Q("0.7091") and reverse < Q("0.2448"), "ball.reverse")
    # A valid forward invariant enclosure with strict rational slack.
    radius, cap = Q("0.95805"), Q(3,5)
    a = radius/(1 + Q(3,20)*radius**2)
    require((a+cap) < radius*(1+cap*a) and radius**2 < Q("0.91786"), "ball.trap")
    require((1-a*cap)**2 * Q("4.09") > 1, "ball.reciprocal")
    return dict(sphere_cases=16, ball_cases=32,
                floor_billionths=[int(z*10**9) for z in (r7, u8, reverse)])


def bridge(row, a, b):
    """A planar special orthogonal witness embedded in dimension 64."""
    x, y = row[:2]
    return (a*x-b*y, b*x+a*y) + row[2:]


def bridge_checks():
    frames = [tuple(int(i == j) for i in range(64)) for j in range(64)]
    a, b = Q(3,5), Q(4,5)
    cols = [bridge(x, a, b) for x in frames]
    require(all(dot(x, y) == int(i == j) for i, x in enumerate(cols)
                for j, y in enumerate(cols)), "bridge.gram")
    require(cols[0][0]*cols[1][1] - cols[1][0]*cols[0][1] == 1, "bridge.det")
    require(sq(bridge(frames[0], 2, 0)) == 4, "bridge.unchecked")
    return len(cols)


def board(u, z, parallel, transverse):
    """Return unscaled content and the non-exponential mass multiplier.
    z represents exp(-phi), u is the already clipped direction cosine.
    parallel=N*q0, transverse=<q_perp,k_perp>. Distance decay is separable.
    """
    t = Q(1-z*z, 1+z*z)
    sec = Q(2*z, 1+z*z)
    den = 1 + t*u
    return Q((u+t)*parallel + sec*transverse, den), (1+z*z)*den*Q(1,2)


def causal(prob, att, dots):
    mass = dot(prob, tuple(x*x for x in att))
    return mass, dot(att, dots)


def loxo_checks():
    for u, z in product((Q(-3,5), Q(0), Q(3,5)), (Q(1), Q(1,2), Q(2,7))):
        m, mass = board(u, z, 7, -3)
        left, right = 1+u, z*z*(1-u)
        require(2*mass == left+right and mass > 0, "loxo.mass")
        require(m*(left+right) == 7*(left-right)-6*z, "loxo.content")
        x = board(u, z, 1, 0)[0]
        y = board(u, z, 0, 1)[0]
        require(x*x + (1-u*u)*y*y == 1, "loxo.axis")
    require(board(0, Q(1,2), 0, 0)[1] != board(Q(3,5), Q(1,2), 0, 0)[1],
            "loxo.content_bias")
    # A dyadic/rational norm with the production epsilon, collinear key.
    eps = Q(1, 10**12)
    n, key = (1+eps)/2, (1-eps)/2
    clipped = Q(999999, 1000000)
    require(n*n == key*key+eps and key > n*clipped and
            board(clipped, 1, n, 0)[0] != key, "loxo.diagonal")
    mass, dotprod = causal((Q(1,4), Q(3,4)), (1, Q(1,2)), (2, 4))
    require(mass == Q(7,16) and dotprod == 4, "loxo.planes")
    require(causal((Q(1,4), Q(3,4)), (1,1), (2,4)) == (1,6), "loxo.uniform")
    # Noncommuting real 2x2 positive weights, exact inverse square root
    # for their diagonal sum. The sandwich sums to identity.
    a, b = ((1,1),(1,2)), ((3,-1),(-1,7))
    out = [[sum(Q(w[i][j], (i+2)*(j+2)) for w in (a,b)) for j in range(2)] for i in range(2)]
    require(out == [[1,0],[0,1]], "loxo.povm")
    return dict(board_pairs=9, diagonal_deficit=str(key-clipped*n), causal_mass=str(mass))


def reject_constant(token):
    raise Finding("json.nonfinite")


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "json.duplicate")
    return obj


def fixtures():
    return tuple(json.loads((ROOT / p).read_bytes(), parse_float=Q,
                            parse_constant=reject_constant, object_pairs_hook=unique)
                 for p in (FUSION, BEST))


def numeric(x):
    return type(x) in (int, Q)


def validate_record(entry):
    require(entry.get("dry_run") is False and entry.get("backend") == "gpu", "bench.live")
    cfg, build = entry["config"], entry["build"]
    require(build.get("arch") == "sm_89" and build.get("compile_ok") is True, "bench.arch")
    require(not any(x.get("fallback") for x in (entry, cfg, build)), "bench.fallback")
    require(numeric(build.get("ptxas_compile_ms")) and build["ptxas_compile_ms"] > 0, "bench.ptxas")
    require(type(build.get("registers")) is int and 0 < build["registers"] <= 255, "bench.regs")
    split = cfg["split_cta"]
    nreg = build.get("registers_split")
    require(split in (1,2,4) and type(nreg) is int and
            0 <= nreg <= build["registers"] and (nreg > 0) == (split > 1), "bench.split")
    require(all(type(build.get(k)) is int and 0 < build[k] <= LIMIT
                for k in ("smem_bytes", "smem_bytes_split")), "bench.smem")
    require(build["tier"] == cfg["smem_tier_resolved"] in (1,2,3), "bench.tier")
    counts = tuple(build.get(k) for k in ("stack_frame_bytes", "spill_stores_bytes", "spill_loads_bytes"))
    require(all(type(x) is int and x >= 0 for x in counts), "bench.spill_fields")
    passed, why = entry["passed"], entry["reject_reasons"]
    par, perf = entry["parity"], entry["bench"]
    if any(counts):
        require(passed is False, "bench.spill_pass")
        require(len(why) == 1 and why[0].startswith("REGISTER_SPILL(") and
                tuple(map(int, re.findall(r"(\d+)B", why[0]))) == counts, "bench.spill_label")
        require(par is None and perf is None, "bench.spill_run")
        return "spill"
    require(isinstance(par, dict) and isinstance(perf, dict), "bench.missing")
    require(all(numeric(par.get(k)) and par[k] >= 0 for k in
                ("top1_pct", "val_mae", "ring_diff", "vs_fp32_top1_pct")), "bench.parity_fields")
    require(max(par["top1_pct"], par["vs_fp32_top1_pct"]) <= 100, "bench.range")
    require(par["ring_diff"] <= Q(1,10**6), "bench.ring")
    mae = Q(1,200) if cfg["precision"] == "fp16" else Q(1,100)
    require(par["val_mae"] <= mae, "bench.mae")
    require(passed is (par["top1_pct"] >= 98), "bench.top1")
    if passed:
        require(why == [], "bench.pass_label")
        require(par["top1_pct"] == 100 and par["ring_diff"] == 0, "bench.observed")
    else:
        require(len(why) == 1 and why[0].startswith("PARITY_TOP1(") and
                [Q(v) for v in re.findall(r"([0-9.]+)%", why[0])] ==
                [round(Q(par["top1_pct"]), 2), 98], "bench.parity_label")
    require(perf.get("used_synthetic_val") is True, "bench.synthetic")
    measurements = perf["by_batch"]
    require(set(measurements) == {"1","8","16","32","64","256"}, "bench.batches")
    for batch, rec in measurements.items():
        for tag in ("", "kern_", "pipe_"):
            rate, us = rec[tag+"bps"], rec[tag+"us"]
            require(numeric(rate) and numeric(us) and min(rate, us) > 0, "bench.sign")
            # Independent rounding to 0.1 board/s and 0.001 us.
            require(abs(rate*us-int(batch)*10**6) <=
                    Q(rate,2000)+Q(us,20)+Q(1,40000), "bench.units")
    require(perf["peak_bps"] == max(m["pipe_bps"] for m in measurements.values()) and
            perf["peak_kern_bps"] == max(m["kern_bps"] for m in measurements.values()), "bench.peak")
    require(perf["b32_us"] == measurements["32"]["us"], "bench.latency")
    return "pass" if passed else "parity"


def balanced(e):
    b = e["bench"]
    return Q(13*b["peak_bps"] + Q(7*32000000, b["b32_us"]), 20)


def benchmark(p, b):
    trials = p["results"]
    good, bad = b["gpu_candidates"], b["gpu_rejected"]
    require((len(trials), len(good), len(bad)) == (21,15,5), "bench.census")
    require(all(t["passed"] is t["result"]["passed"] and t["dry_run"] is False
                for t in trials), "bench.wrapper")
    require(len({(t["ckpt_basename"], t["result"]["id"]) for t in trials}) == 21,
            "bench.identity")
    records = [t["result"] for t in trials]
    results = [validate_record(x) for x in records]
    require(results.count("spill") == 1 and results.count("parity") == 1, "bench.rejects")
    require(all(validate_record(x) == "pass" for x in good), "bench.selection")
    require(all(validate_record(x) == "parity" for x in bad), "bench.exclusion")
    winner = b["best_gpu"]
    validate_record(winner)
    require(b["objective"] == "balanced" and good == sorted(good, key=balanced, reverse=True)
            and good[0] == winner, "bench.rank")
    require(winner["parity"]["vs_fp32_top1_pct"] == Q("70.312"), "bench.fp32")
    output = []
    for group in (records, good):
        accepted = [x for x in group if x["passed"]]
        fp = [x["parity"]["vs_fp32_top1_pct"] for x in accepted]
        output.append(dict(passes=len(accepted), fp32_min=str(min(fp)),
                           under98=sum(a < 98 for a in fp),
                           max_rates={str(limit): {field: str(max(
                               q[field] for x in accepted for size,q in x["bench"]["by_batch"].items()
                               if int(size) <= limit)) for field in ("pipe_bps","bps","kern_bps")}
                                      for limit in (1,64,256)}))
    return dict(groups=output, winner=winner["id"], balanced_score=str(balanced(winner)),
                rejects=dict(spill=1, parity=6), synthetic_runs=40)


def verify():
    check_inputs()
    return dict(layout=check_layout(), hierarchy=hierarchy(), rotations=cayley(),
                boost=boost_checks(), bridge=bridge_checks(), loxo=loxo_checks(),
                reports=benchmark(*fixtures()))


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
