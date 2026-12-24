"""Deterministic CPU audit of the archived measurements. No GPU libraries."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import ast
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random
import statistics

ROOT = Path(__file__).resolve().parent
DENSE, FULL, MCP, SYNC, NULL = ("dense_fp16_blind", "ungated_ternary_bulk",
                                "async_hardware_mcp", "sync_nvidia_smi_poll",
                                "shuffled_telemetry_null")
CASES = [(DENSE, "cublas"), (FULL, "torch"), (FULL, "triton"),
         (MCP, "torch"), (MCP, "triton"), (SYNC, "triton"), (NULL, "triton")]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def near(x, y):
    return math.isclose(x, y, abs_tol=1e-12, rel_tol=1e-10)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def xor_gate(row):
    n = row["n"]
    scores = row["scores"]
    require(len(scores) == len(row["features"]) == n*n, "shape")
    delta = scores[0] + scores[n+1] - scores[1] - scores[n]
    require(near(delta, -2), "additive wall")
    require(row["correct"] == n*n and 0 <= row["drift"] < 1e-13, "GPU XOR")
    for k, (feat, score) in enumerate(zip(row["features"], scores)):
        i, j = divmod(k, n)
        expected = []
        for g in range(8):
            bit = g % (n.bit_length()-1)
            a, b = (i >> bit) & 1, (j >> bit) & 1
            same = int(a == b)
            expected.extend([same, 1, same, same, 1, same, b-a, b-a])
        norm = math.hypot(*expected)
        require(len(feat) == 64 and max(abs(x-y/norm) for x, y in zip(feat, expected))
                < 1e-13, "RoPE invariance")
        decoded = n-1-sum((1 << b)*feat[8*b]/feat[8*b+1] for b in range(n.bit_length()-1))
        require(near(score, decoded) and near(score, i ^ j), "XOR")


def unpack(byte, decoded):
    require(0 <= byte < 256 and all(v in (-1, 0, 1) for v in decoded)
            and byte == sum((v+1) << (2*i) for i, v in enumerate(decoded)), "unpack")


def mask(m):
    require(len(m) == len(set(m)) == 14 and min(m) >= 0 and max(m) < 64, "tile cap")


def rank(r):
    bits = 32*(8*(2*4096*r+r*r)+32**2)+524288
    require(0 < r and bits <= 4*2**23, "SRAM spill")


def null_route(actual, canonical, expected):
    mask(actual)
    require(actual == expected and actual != canonical, "null substitution")


def model_checks(d):
    require((d["d"], d["layers"], d["tiles"], d["rank"]) == (4096, 32, 64, 8), "model")
    rank(d["rank"])
    rank(15)
    require(len(d["weights"]) == len({w["packed"] for w in d["weights"]}) == 32, "layers")
    require(len(d["bytes"]) == 256 and list(map(len, d["decoded"])) == [256]*4, "decode sample")
    for b, cols in zip(d["bytes"], zip(*d["decoded"])):
        unpack(b, cols)
    require([(r["n"], r["pos"]) for r in d["xor"]] ==
            [(n, pos) for n in (4, 8) for pos in (4095, 1_000_000)], "gate coverage")
    for r in d["xor"]:
        xor_gate(r)
    require(len(d["routes"]) == 8 and len(d["nulls"]) == 64, "tables")
    for i, route in enumerate(d["routes"]):
        mask(route)
        require(route == [(8*i+j) % 64 for j in range(14)], "route")
    rng = random.Random(325)
    for table in d["nulls"]:
        require(len(table) == 8, "null count")
        for m, canonical in zip(table, d["routes"]):
            null_route(m, canonical, rng.sample(range(64), 14))
    for j in range(4):
        offset = (j//2)*32
        require(d["live_masks"][j] == [d["routes"][(k//8) ^ (k%8)]
                                        for k in range(offset, offset+32)], "GPU masks")
    require([(r["batch"], r["tiles"], r["backend"]) for r in d["kernel_checks"]] ==
            [(b, c, f) for b in (1, 8, 32) for c in (64, 14, 8) for f in ("eager", "fused")],
            "kernel coverage")
    for r in d["kernel_checks"]:
        require(0 <= r["rel_l2"] < .002 and len(r["reference"]) == len(r["output"]) == 8
                and all(abs(a-b) < .06 + .002*abs(b) for a, b in zip(r["output"], r["reference"])),
                "kernel mismatch")


def safe(s):
    require(0 < s["gpu_c"] < 82 and 0 <= s["vram_mib"] < 3900
            and s["throttle"] & 0xc8 == 0, "safety bypass")


def tier(s, upper):
    if upper >= .98 or s["gpu_c"] >= 79 or s["vram_mib"] >= 3600:
        return [8, 4, "fp16"]
    return [14, 8, "fp32"]


def steering(s, upper):
    require(tier(s, upper) == s["action"], "steering")


def filter_replay(d):
    # Reconstruct the diagonal Gaussian in information form, independently
    # of the worker's covariance update. Only direct measurements enter.
    noise = [.0004, .0009, .0064, .0025, .01]
    drift = [.0001, .0003, .0016, .0007, .002]
    variance, mean = [.04]*5, None
    samples = d["samples"]
    for q, s in enumerate(samples):
        safe(s)
        require(s["seq"] == q and s["ns"] <= s["power_ns"] <= s["rapl_ns"] <= s["published"]
                and s["power_w"] > 0 and min(s["sm_mhz"], s["mem_mhz"], s["cpu_c"]) > 0, "sensor")
        watts = 0.
        if q:
            old = samples[q-1]
            require(old["published"] < s["ns"], "sequence")
            delta = (s["rapl_uj"] - old["rapl_uj"]) % d["sensors"]["wrap_uj"]
            watts = 1000*delta/(s["rapl_ns"]-old["rapl_ns"])
        require(near(watts, s["pkg_w"]), "RAPL")
        z = [s["gpu_c"]/82, s["vram_mib"]/4096, s["power_w"]/180, s["cpu_c"]/110, watts/140]
        if mean is None:
            mean = z.copy()
        variance = [a+b for a, b in zip(variance, drift)]
        remaining = set(range(5))
        require(len(s["state"]["order"]) == 3, "filter count")
        for chosen in s["state"]["order"]:
            options = []
            for i in remaining:
                trial = variance.copy()
                trial[i] = 1/(1/variance[i]+1/noise[i])
                options.append((max(trial), sum(trial), i, trial))
            _, _, i, post = min(options)
            require(chosen == i, "SEIG-5")
            mean[i] = post[i]*(mean[i]/variance[i]+z[i]/noise[i])
            variance = post
            remaining.remove(i)
        upper = max(m+math.sqrt(v) for m, v in zip(mean, variance))
        state = s["state"]
        require(all(near(a,b) for a,b in zip(mean+variance, state["mean"]+state["diag"], strict=True))
                and near(upper, state["upper"]), "posterior")
        steering(s, upper)
        j = q//4*4 - 4 + (q%4+1)%4 if q >= 4 else 0
        src = samples[j]
        key = (round(src["power_w"]*1000)+src["sm_mhz"]+src["gpu_c"]) % 64
        require(s["shuffled_seq"] == j and s["shuffled_key"] == key, "shuffle")
    segment = [s["ns"] for s in samples
               if d["windows"][0]["steps"][0][0] <= s["ns"] <= d["windows"][-1]["finish"]]
    intervals = [(b-a)/1e6 for a, b in zip(segment, segment[1:])]
    hz = 1000/statistics.mean(intervals)
    require(19 <= hz <= 21 and max(intervals) < 150, "sampling cadence")
    return [hz, max(intervals)]


def fresh(t, sample):
    require(sample["published"] <= t <= sample["ns"]+150_000_000, "stale")


def steps(w, samples):
    policy = w["policy"]
    raw = w["steps"]
    end = raw[0][0]
    ages = []
    for start, stop, event, tax, seq, tiles, r, prec, idx, line in raw:
        require(end <= start < stop and 0 < event <= (stop-start)/1e6+.05
                and 0 <= tax < stop-start, "timing")
        end = stop
        if policy in (DENSE, FULL):
            require([tax,seq,tiles,r,prec,idx,line] == [0,None,64,0,"fp16",0,None], "blind")
            continue
        require(tax > 0 and 4 <= seq < len(samples), "snapshot")
        s = samples[seq]
        fresh(start, s)
        if seq + 1 < len(samples):
            require(start <= samples[seq+1]["published"], "superseded")
        ages.append((start-s["ns"])/1e6)
        require([tiles, r, prec] == s["action"] == [14,8,"fp32"], "matched budget")
        require(idx == (1+s["shuffled_key"] if policy == NULL else 0), "null key")
        if policy == SYNC:
            c, p, mem, sm, mc, flags = line.split(",")
            require(min(float(p), int(sm), int(mc)) > 0, "sync fields")
            safe(dict(gpu_c=int(c), vram_mib=float(mem), throttle=int(flags.strip(), 0)))
        else:
            require(line is None, "subprocess")
    require(w["finish"] == end and w["steady"] - raw[0][0] >= 850_000_000
            and end-w["steady"] >= 1_000_000_000 and 0 < w["output_norm"] < math.inf, "window")
    return max(ages, default=0)


def summarize(w, samples):
    a, b = w["steady"], w["finish"]
    pts = [(s["power_ns"], s["power_w"]) for s in samples if a <= s["power_ns"] <= b]
    require(len(pts) >= 18, "power coverage")
    # Each observation covers the interval between the two neighboring
    # midpoints. This is equivalent to trapezoids with clamped endpoints.
    edges = [a] + [(l[0]+r[0])/2 for l,r in zip(pts, pts[1:])] + [b]
    j = math.fsum(p*(r-l)/1e9 for (_,p), l, r in zip(pts, edges[:-1], edges[1:], strict=True))
    rows = [row for row in w["steps"] if row[0] >= a]
    n, sec = len(rows), (b-a)/1e9
    tax = sorted(row[3]/1e3 for row in rows)
    t = statistics.mean(tax)
    stat = dict(steps=n, wall_ms=sec*1000/n, event_ms=statistics.mean(row[2] for row in rows),
                nvml_avg_power_w=j/sec, energy_j_per_step=j/n, energy_j_per_token=j/(n*w["batch"]),
                edp_js=j*sec/n**2, telemetry_us=t, telemetry_pct=t*n/1e4/sec)
    require(all(near(v,w["stats"][k]) for k,v in stat.items()), "metric")
    require(0 < w["stats"]["peak_mib"] < 4096, "peak")
    stat.update(peak_mib=w["stats"]["peak_mib"], power_samples=len(pts),
                p95_us=tax[math.ceil(.95*n)-1], max_us=max(tax),
                reads_ge_5us=sum(t >= 5 for t in tax))
    return stat


def fault_tests(d):
    caught = []

    def reject(tag, reason, fn, *args):
        try:
            fn(*args)
        except ValueError as exc:
            require(str(exc) == reason, "wrong rejection "+tag)
            caught.append(tag)
        else:
            raise ValueError("missed "+tag)

    row = d["xor"][-1]
    phi = [f.copy() for f in row["features"]]
    # Rotate v alone by pi/2 in band zero at key (0,0).
    phi[0][0], phi[0][6] = 0., phi[0][0]
    reject("F01", "RoPE invariance", xor_gate, dict(row, features=phi))
    reject("F02", "additive wall", xor_gate, dict(row, scores=[i+j for i in range(8) for j in range(8)]))
    s = d["samples"][0]
    reject("F03", "stale", fresh, s["ns"]+150_000_001, s)
    reject("F04a", "safety bypass", safe, dict(s,gpu_c=82))
    reject("F04b", "safety bypass", safe, dict(s,vram_mib=4096))
    reject("F04c", "safety bypass", safe, dict(s,throttle=0x80))
    route = d["routes"][0]
    reject("F05", "tile cap", mask, route+[14])
    reject("F06", "null substitution", null_route, route, route, d["nulls"][0][0])
    reject("F07", "SRAM spill", rank, 16)
    reject("F08", "unpack", unpack, d["bytes"][0]^1, [r[0] for r in d["decoded"]])
    altered = dict(s, state=dict(s["state"], order=[0,1,2]))
    reject("F09", "SEIG-5", filter_replay, dict(d,samples=[altered]))
    w = d["windows"][0]
    reject("F10", "metric", summarize, dict(w,stats=dict(w["stats"],edp_js=0)), d["samples"])
    reject("F11", "steering", steering, dict(s,gpu_c=79), .8)
    reject("F12", "steering", steering, dict(s,vram_mib=3600), .8)
    reject("F13", "steering", steering, s, .99)
    return caught


def main():
    path = ROOT / "gpu_live_trace.json"
    receipt = digest(path)
    require(receipt == "bb965c5e4bad49a5530a278239014481f0da153b3f3d714e2d9ab93800e6b28e",
            "unexpected measurement")
    require(path.with_suffix(".sha256").read_text() == f"{receipt}  {path.name}\n", "trace SHA")
    d = json.loads(path.read_bytes())
    require(set(d["sources"]) == {"async_telemetry_daemon.py","sm86_passive_mcp_bench.py"}, "sources")
    for f in [Path(__file__), *(ROOT/name for name in d["sources"])]:
        if f.name in d["sources"]:
            require(digest(f) == d["sources"][f.name], "source SHA")
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))), "assert")
    require(d["schema"] == 1 and d["sm"] == 86 and "3080" in d["device"], "device")
    require(0 < d["worker_wall_s"] < 90 and d["allocated_exit"] == 0
            and 0 <= d["post_exit_mib"] < 50, "exit")
    samples = d["samples"]
    model_checks(d)
    hz, gap = filter_replay(d)
    rng = random.Random(d["seed"])
    expected = []
    for b in (1, 8, 32):
        cases = CASES.copy()
        rng.shuffle(cases)
        expected.extend((b, p, k) for p, k in cases)
    require(expected == [(w["batch"], w["policy"], w["backend"]) for w in d["windows"]], "matrix")
    require(d["peak_mib"] == max([d["setup_peak_mib"]]+[w["stats"]["peak_mib"]
                                                      for w in d["windows"]]) < 4096, "VRAM")
    metrics, ages = {}, []
    end = samples[0]["ns"]
    for w in d["windows"]:
        require(w["steps"][0][0] > end, "overlap")
        end = w["finish"]
        ages.append(steps(w, samples))
        key = f'{w["batch"]}/{w["policy"]}/{w["backend"]}'
        metrics[key] = summarize(w, samples)
    print(json.dumps(dict(trace_sha256=receipt, status="replay PASS", faults=fault_tests(d),
                          metrics=metrics, max_snapshot_age_ms=max(ages), measurement_hz=hz,
                          max_gap_ms=gap, samples=len(samples),
                          flags=Counter(hex(s["throttle"]) for s in samples),
                          xor_correct=sum(r["correct"] for r in d["xor"]),
                          max_drift=max(r["drift"] for r in d["xor"])),
                     sort_keys=True, separators=(",",":"), allow_nan=False))


if __name__ == "__main__":
    main()
