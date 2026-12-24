"""Reconstruct decisions, timing, traffic and energy from immutable raw observations."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import ast
import hashlib
import json
import math
from pathlib import Path
import random
import runpy
import statistics

ROOT = Path(__file__).resolve().parent
REGIMES = [[14, 8], [10, 4]]
BATCHES = (1, 8, 32)
ORDER = ("Dense Full Fixed14 MCP Null", "Null MCP Fixed14 Full Dense",
         "MCP Null Fixed14 Dense Full", "Full Dense Fixed14 Null MCP")
TARGETS = {1: (.50, .65, 5, 2.5), 8: (.52, .67, 5, 2.5), 32: (.86, 1.01, 3, 3)}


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
    require(row["correct"] == n*n and 0 <= row["drift"] <= 1e-14, "GPU XOR")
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
                <= 1e-14, "RoPE invariance")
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
    for row in d["xor"]:
        n = row["n"]
        expected = [k//n ^ k%n for k in range(n*n)]
        require(len(row["fp32_scores"]) == n*n and all(abs(s-t) < 1e-5 for s,t in
                zip(row["fp32_scores"], expected)), "FP32 routing")
        require(row["masks"] == [d["routes"][i] for i in expected], "GPU masks")
    expected = [(b, c, r, table, 3 if table else 0) for b in BATCHES
                for c,r in ((0,0), (64,0), *REGIMES) for table in ((0,19) if r else (0,))]
    require(expected == [(t["batch"], t["tiles"], t["rank"], t["table"], t["phase"])
                         for t in d["checks"]], "stack coverage")
    for t in d["checks"]:
        stack_check(t)


def stack_check(t):
    # The unmodified FP16 cuBLAS comparator is a measured baseline.
    errors = t["rel_l2"]
    require(len(errors) == 32 and all(0 <= e < math.inf for e in errors), "error vector")
    if t["tiles"]:
        require(max(errors) < .001, "fused L2")
    ref, out = t["reference"], t["output"]
    require(len(ref) == len(out) == 8 and all(abs(x-y) < (.005 if t["tiles"] else .03)
            for x,y in zip(ref, out)), "output sample")


def safe(s):
    require(0 < s["gpu_c"] < 78 and 0 <= s["vram_mib"] < 3900
            and s["throttle"] & 0xc8 == 0, "safety bypass")


def steering(s, upper):
    limited = s["gpu_c"] >= 72 or upper >= .98 or s["vram_mib"] >= 3600
    require(s["action"] == REGIMES[int(limited)], "steering")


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
        z = [s["gpu_c"]/78, s["vram_mib"]/(7.7*1024), s["power_w"]/80, s["cpu_c"]/110, watts/140]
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
        require(not s["paused"] and s["word"] == 256*q+2*(key+1)+REGIMES.index(s["action"]),
                "packed word")
    segment = [s["ns"] for s in samples
               if d["windows"][0]["steps"][0][0] <= s["ns"] <= d["windows"][-1]["finish"]]
    intervals = [(b-a)/1e6 for a, b in zip(segment, segment[1:])]
    hz = 1000/statistics.mean(intervals)
    require(19 <= hz <= 21 and max(intervals) < 150, "sampling cadence")
    return [hz, max(intervals)]


def fresh(t, sample):
    require(sample["published"] <= t <= sample["ns"]+150_000_000, "stale")


def synthetic():
    # Exercise the very same decision function offline. No sensor is constructed.
    controller = runpy.run_path(str(ROOT/"async_telemetry_daemon_v2.py"))["Controller"]
    base = dict(throttle=0, vram_mib=1500, power_w=35, cpu_c=64, pkg_w=32)
    ctrl = controller()
    temps = [60]*30 + [71,72,73,71]
    actions = [list(ctrl.update(dict(base, gpu_c=t))[0]) for t in temps]
    require(actions == [REGIMES[0]]*31 + [REGIMES[1]]*2 + [REGIMES[0]], "injected thermal")
    ctrl = controller()
    power = [list(ctrl.update(dict(base, gpu_c=60, power_w=w))[0])
             for w in [30]*30+[80]*24+[30]*24]
    require(power[29] == power[-1] == REGIMES[0] and power[53] == REGIMES[1], "injected power")
    return dict(temperature_c=temps[-4:], actions=actions[-4:], thermal_changes=2,
                power_changes=sum(a!=b for a,b in zip(power,power[1:])))


def step_checks(w, samples):
    policy = w["policy"]
    end = w["start"]
    ages = []
    for i,(begin, stop, event, cost, word, graph, command) in enumerate(w["steps"]):
        require(end <= begin < stop and 0 < event <= (stop-begin)/1e6+.01
                and 0 <= cost < stop-begin, "timing")
        end = stop
        q = word >> 8
        require(4 <= q < len(samples) and samples[q]["word"] == word, "snapshot")
        s = samples[q]
        fresh(begin,s)
        require(q+1 == len(samples) or begin <= samples[q+1]["published"], "superseded")
        ages.append((begin-s["ns"])/1e6)
        if policy in ("Dense","Full"):
            require(cost == graph == command == 0, "blind")
        else:
            expected = 0 if policy == "Fixed14" else REGIMES.index(s["action"])
            require(cost > 0 and graph == expected, "graph selection")
            table = 1+s["shuffled_key"] if policy == "Null" else 0
            require(command == table*4+i%4, "command")
    require(end == w["finish"] and 300_000_000 <= end-w["start"] < 350_000_000, "window")
    require(w["replay_allocated"] == 0, "allocation")
    return max(ages)


def energy(w, samples):
    a,b = w["start"],w["finish"]
    pts = [(s["power_ns"],s["power_w"]) for s in samples if a <= s["power_ns"] <= b]
    require(len(pts) >= 4, "power coverage")
    edges = [a]+[(p[0]+q[0])/2 for p,q in zip(pts,pts[1:])]+[b]
    j = math.fsum(p*(r-l)/1e9 for (_,p),l,r in zip(pts,edges[:-1],edges[1:],strict=True))
    require(near(j,w["joules"]), "energy")
    return j


def changes(pairs):
    return [[t,q,old,new] for (_,_,old),(t,q,new) in zip(pairs,pairs[1:]) if old != new]


def traffic(policy, cool):
    if policy == "Dense":
        return 32*4096**2*2
    if policy == "Full":
        return 32*4096**2//4
    c,r = REGIMES[cool]
    return 32*(c*64*4096//4 + 2*4096*r*4)


def summarize(windows, samples):
    policy = windows[0]["policy"]
    rows = [r for w in windows for r in w["steps"]]
    joules = sum(energy(w,samples) for w in windows)
    duration = sum(w["finish"]-w["start"] for w in windows)/1e9
    n = len(rows)
    wall = duration*1000/n
    read = statistics.mean(r[3] for r in rows)/1000
    return dict(steps=n, cool=sum(r[5] for r in rows), wall_ms=wall,
                event_ms=statistics.mean(r[2] for r in rows), board_w=joules/duration,
                j_step=joules/n, edp=joules/n*wall/1000,
                gb_s=sum(traffic(policy,r[5]) for r in rows)/duration/1e9,
                read_us=read, tax_pct=read/(10*wall))


def compare(metrics):
    results = {}
    for b, (lo, hi, dense, full) in TARGETS.items():
        for p in ("MCP", "Fixed14"):
            key = f"{b}/{p}"
            w = metrics[key]["wall_ms"]
            sd = metrics[f"{b}/Dense"]["wall_ms"]/w
            sf = metrics[f"{b}/Full"]["wall_ms"]/w
            results[key] = dict(dense_x=sd, full_x=sf, in_band=lo <= w <= hi,
                                beats_ceiling=w < lo, speedups_pass=sd > dense and sf > full,
                                read_pass=metrics[key]["tax_pct"] < .1)
    return results


def baseline(d):
    path = ROOT/"gpu_live_trace.json"
    require(digest(path) == "bb965c5e4bad49a5530a278239014481f0da153b3f3d714e2d9ab93800e6b28e",
            "V1 SHA")
    old = json.loads(path.read_bytes())
    require(all(old[k] == d[k] for k in ("weights","residual_sha","routes","nulls")), "model parity")
    names = dict(dense_fp16_blind="Dense", ungated_ternary_bulk="Full",
                 async_hardware_mcp="MCP", shuffled_telemetry_null="Null")
    result = {}
    for w in old["windows"]:
        if w["backend"] == "torch" or w["policy"] not in names:
            continue
        p = names[w["policy"]]
        s = w["stats"]
        result[f'{w["batch"]}/{p}'] = dict(wall_ms=s["wall_ms"], event_ms=s["event_ms"],
            board_w=s["nvml_avg_power_w"], j_step=s["energy_j_per_step"], edp=s["edp_js"],
            gb_s=traffic(p,0)/1e6/s["wall_ms"], read_us=s["telemetry_us"], tax_pct=s["telemetry_pct"])
    require(len(result)==12, "baseline")
    return result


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
    phi[0][0],phi[0][6] = 0.,phi[0][0]
    reject("chirality", "RoPE invariance", xor_gate, dict(row,features=phi))
    reject("additive", "additive wall", xor_gate, dict(row,scores=[i+j for i in range(8) for j in range(8)]))
    reject("drift", "GPU XOR", xor_gate, dict(row,drift=1.1e-14))
    s = d["samples"][0]
    reject("expired", "stale", fresh, s["ns"]+150_000_001,s)
    reject("hot", "safety bypass", safe, dict(s,gpu_c=78))
    reject("VRAM", "safety bypass", safe, dict(s,vram_mib=4096))
    reject("brake", "safety bypass", safe, dict(s,throttle=0x80))
    route = d["routes"][0]
    reject("overflow", "tile cap", mask, route+[14])
    reject("null", "null substitution", null_route, route,route,d["nulls"][0][0])
    reject("decode", "unpack", unpack, d["bytes"][0]^1,[r[0] for r in d["decoded"]])
    reject("threshold", "steering", steering, dict(s,gpu_c=72,action=REGIMES[0]),.8)
    reject("posterior", "steering", steering, dict(s,action=REGIMES[0]),.99)
    altered = dict(s,state=dict(s["state"],order=[0,1,2]))
    reject("filter", "SEIG-5", filter_replay, dict(d,samples=[altered]))
    t = d["checks"][-1]
    reject("layer 32", "fused L2", stack_check, dict(t,rel_l2=t["rel_l2"][:-1]+[.001]))
    w = next(w for w in d["windows"] if w["policy"] == "Null")
    reject("joules", "energy", energy, dict(w,joules=0),d["samples"])
    reject("allocation", "allocation", step_checks, dict(w,replay_allocated=512),d["samples"])
    for col,reason in ((4,"snapshot"),(5,"graph selection"),(6,"command")):
        first = w["steps"][0].copy()
        first[col] ^= 1
        reject(reason,reason,step_checks,dict(w,steps=[first]+w["steps"][1:]),d["samples"])
    return caught


def main():
    path = ROOT/"gpu_live_trace_v2.json"
    receipt = digest(path)
    require(receipt == "e7403250c940ad88ac42a07d4fabb6f8922cf820e4013249fd84c571a6953bac",
            "measurement SHA")
    require(path.with_suffix(".sha256").read_text() == f"{receipt}  {path.name}\n", "receipt")
    d = json.loads(path.read_bytes())
    require(set(d["sources"]) == {"sm86_passive_mcp_v2_cudagraph.py",
            "async_telemetry_daemon_v2.py","SOP27_WHY_PEEL_GPU_ASYNC_MCP.md"}, "source set")
    for f in [Path(__file__), *(ROOT/name for name in d["sources"])]:
        if f.name in d["sources"]:
            require(digest(f) == d["sources"][f.name], "source SHA")
        if f.suffix == ".py":
            require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),
                    "bare assert")
    require(d["schema"] == 2 and d["sm"] == 86 and "3080 Laptop" in d["device"]
            and d["regimes"] == REGIMES and d["seed"] == 324, "device")
    require(0 < d["worker_wall_s"] < 60 and 0 <= d["post_exit_mib"] < 50
            and 0 < d["peak_mib"] <= d["peak_reserved_mib"] < 4096
            and d["allocated_exit"] == 0, "cleanup")
    model_checks(d)
    old = baseline(d)
    hz,gap = filter_replay(d)
    samples, windows = d["samples"], d["windows"]
    expected = [(b,k,p) for b in BATCHES for k,order in enumerate(ORDER) for p in order.split()]
    require(expected == [(w["batch"], w["block"], w["policy"]) for w in windows]
            and not d["interrupted"], "interleaving")
    ages = []
    prev = samples[0]["ns"]
    for w in windows:
        require(prev < w["start"], "overlap")
        ages.append(step_checks(w,samples))
        prev = w["finish"]
    require(prev-samples[0]["ns"] < d["worker_wall_s"]*1e9, "duration")
    sensors = changes([(s["published"],s["seq"],REGIMES.index(s["action"])) for s in samples])
    live = changes([(r[0],r[4]>>8,r[5]) for w in windows if w["policy"]=="MCP" for r in w["steps"]])
    require(sensors == d["sensor_changes"] and live == d["mcp_changes"], "transitions")
    metrics = {f"{b}/{p}": summarize([w for w in windows if (w["batch"],w["policy"]) == (b,p)],samples)
               for b in BATCHES for p in ORDER[0].split()}
    result = dict(status="offline replay PASS", trace_sha256=receipt,
                  measurements=metrics, v1=old, targets=compare(metrics),
                  faults=fault_tests(d), samples=len(samples), hz=hz, max_gap_ms=gap,
                  max_age_ms=max(ages), sensor_changes=sensors, mcp_changes=live,
                  natural_switch_pass=bool(live), offline_only=synthetic(),
                  xor_correct=sum(r["correct"] for r in d["xor"]),
                  max_drift=max(r["drift"] for r in d["xor"]),
                  max_fused_l2=max(max(t["rel_l2"]) for t in d["checks"] if t["tiles"]),
                  max_dense_l2=max(max(t["rel_l2"]) for t in d["checks"] if not t["tiles"]))
    print(json.dumps(result,sort_keys=True,separators=(",",":"),allow_nan=False))


if __name__ == "__main__":
    main()
