"""Offline audit of the sealed Track C evidence. Standard library only.

Exit zero means a consistent replay (including a correctly reported negative
result). A smoke run requires explicit opt-in and can never earn a stage pass.
"""
import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import re

HERE = Path(__file__).resolve().parent
NAMES = ["candidate", "static_haar", "additive_memory", "flat_sliding8"]
PINS = {
    "wiki.train.raw": "9e9fa1ad55b1c2c95b08e37dd8e653f638fac2c6de904b79e813611eefbc985f",
    "manifest_c.json": "4f56cc2662272b44f856389b196521a91f12016e421bbb581aeb284152d23926",
    "manifest_c.sha256": "54ff90e859afe4f1a1d7009b4ff61f91cc12bc1d3e79f52c54670ad7a678487c",
    "build_manifest_c.py": "131c6524735243787bc5c49d332925a84c7b128305f86714b191b192a617d923",
    "hermitian_weft_model.py": "578381d99fde8f16743790ed23dc5df3ceda0504fd0f0e093acc9b951c074008",
}


class Invalid(ValueError):
    pass


def demand(value, key):
    if not value:
        raise Invalid(key)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def unique(pairs):
    demand(len(dict(pairs)) == len(pairs), "duplicate field")
    return dict(pairs)


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def finite(x):
    if isinstance(x, float):
        demand(math.isfinite(x), "nonfinite")
    elif isinstance(x, (dict, list)):
        for value in x.values() if isinstance(x, dict) else x:
            finite(value)


def train_digest(wiki, steps):
    # Independently replay the training byte stream, including RNG consumption.
    data = wiki.read_bytes()
    gen = random.Random(328)
    h = hashlib.sha256()
    for _ in range(steps):
        for _ in range(6):
            pos = gen.randint(0, len(data)-512)
            h.update(data[pos:pos+512])
        for _ in range(2):
            keys = [a+b for a in "AB" for b in "ab"]
            gen.shuffle(keys)
            vals = gen.sample(range(10), 4)
            prefix = "".join(f"{k}{v}\n" for k, v in zip(keys, vals))
            body = "".join(chr(gen.randrange(99, 123)) for _ in range(492))
            idx = keys.index(sorted(keys)[gen.randrange(4)])
            h.update(f"{prefix}{body}{keys[idx]}?{vals[idx]}".encode())
    return h.hexdigest()


def sign(first, second):
    wins = sum(a > b for a, b in zip(first, second))
    losses = sum(a < b for a, b in zip(first, second))
    # Symmetry gives the inclusive lower tail at losses.
    n = wins + losses
    term = total = 1
    for i in range(1, losses+1):
        term = term * (n-i+1) // i
        total += term
    p = Fraction(total, 1 << n)
    return (wins, losses, len(first)-n), p


def quality(arms):
    c, s, a, f = [arms[name] for name in NAMES]
    wb, pb = sign(s["bpb"], c["bpb"])
    wa, pa = sign(c["binding"], a["binding"])
    # With four other p=1 hypotheses the first step uses 6, the second 5.
    lo, hi = sorted([pb, pa])
    h1 = min(Fraction(1), 6*lo)
    h2 = min(Fraction(1), max(h1, 5*hi))
    hb, ha = (h1, h2) if pb <= pa else (h2, h1)
    n = len(c["bpb"])
    avg = lambda row: math.fsum(row["bpb"]) / n
    gain, gap = avg(s)-avg(c), avg(c)-avg(f)
    acc = Fraction(sum(c["binding"]), n)
    margin = acc - Fraction(sum(a["binding"]), n)
    gates = {"bpb_holm": hb < Fraction(1, 100), "binding_holm": ha < Fraction(1, 100),
             "gain": gain >= .02, "gap": gap <= .01,
             "accuracy": acc >= Fraction(9, 10), "margin": margin >= Fraction(1, 10)}
    return gates, (gain, gap, float(margin)), [(wb, pb, hb), (wa, pa, ha)]


def check_claim(arms, claimed):
    gates, values, tests = quality(arms)
    demand(gates == claimed, "quality:" + ",".join(k for k in gates if gates[k] != claimed.get(k)))
    return values, tests


def check_telemetry(t, cpu):
    demand(t["throttle_or"] >= 0 and t["throttle_or"] & 200 == 0, "throttle")
    demand(t["xids"] == [], "Xid")
    demand(t["faults"] == [], "NVML")
    if cpu:
        demand(t["samples"] == t["target_hz"] == t["peak_device_bytes"] == 0, "cpu telemetry")
    else:
        demand(t["target_hz"] == 20 and t["elapsed_s"] > 0 and
               abs(t["samples"] - 20*t["elapsed_s"]) <= 3 and t["max_gap_s"] > 0 and
               0 < t["peak_device_bytes"] <= 8053063680 and t["max_temp_c"] > 0, "telemetry")


def audit(r, cpu, hashes, stream):
    finite(r)
    demand(r["schema"] == "lpi328c.s1.v1", "schema")
    demand(r["hashes"] == hashes, "hash")
    n, d, steps = (8, 64, 4) if cpu else (600, 512, 1024)
    demand(r["config"] == dict(n=n, d=d, updates=steps, seed=328, binding_seed=329, chunk=32,
                               warmup=1 if cpu else 51, bytes_per_update=4096,
                               device="cpu" if cpu else "cuda", precision="fp32" if cpu else "bf16/fp32"),
           "protocol")
    for phase in ("pre", "post"):
        demand(set(r[phase]) == set("8 9 10 11 508 509 510 511".split()), "cuts")
        for record in r[phase].values():
            demand(0 <= record["diff"] <= .00001 and record["same_argmax"] is True, phase)
    demand(0 <= r["chunk_diff"] <= .00001, "parity")
    demand(r["allocated_exit"] == 0, "exit VRAM")
    check_telemetry(r["nvml"], cpu)
    rows = r["arms"]
    demand(set(rows) == set(NAMES), "arms")
    demand(set(r["ratios"]) == {"analytical_flops", "measured_flops"}, "ratio fields")
    for field, ratio in r["ratios"].items():
        demand(0 < ratio <= 1.10 and ratio == rows[NAMES[0]][field]/rows[NAMES[3]][field], "FLOP ratio")
    # Reduced closed-form matrix counts per byte. The chunked WY scan adds
    # 269824 operations per 64 channels per byte including both triangular solves.
    elapsed = 0
    for name, row in rows.items():
        demand(row["train_sha256"] == stream, "training stream")
        demand(re.fullmatch("[a-f0-9]{64}", row["checkpoint_sha256"]), "checkpoint digest")
        flat = name == NAMES[-1]
        params = (8 if flat else 12)*(12*d*d+2*d) + 257*d + (0 if flat else 4*d+3)
        demand(row["params"] == params, "parameters")
        expected = (576*d + 1536 + (57344 if flat else 28672))*d
        if not flat:
            expected += (16 if name == "static_haar" else 25)*d + 269824*(d//64)
        demand(row["analytical_flops"] == expected * 4096 * steps, "analytical FLOPs")
        ops = row["measured_ops_per_update"]
        demand(ops and all(type(v) is int and v > 0 for v in ops.values())
               and row["measured_flops"] == steps * sum(ops.values()), "trace")
        # Explicit math SDPA uses two fewer matrix multiplies (MAC units)
        # per pair in backward than fused SDPA with score recomputation.
        dense = row["analytical_flops"]
        demand(row["measured_flops"] in (dense, dense - (8 if flat else 4)*2*512*d*4096*steps),
               "measured FLOPs")
        for part in ("train", "eval"):
            seconds, peak = row[part+"_wall_s"], row[part+"_peak_bytes"]
            demand(seconds > 0 and (peak == 0 if cpu else 0 < peak <= 8053063680), "resources")
            elapsed += seconds
        demand(row["final_loss"] >= 0, "loss")
        b, a = row["bpb"], row["binding"]
        demand(len(b) == n and all(type(z) in (float, int) and z >= 0 for z in b), "docs")
        demand(len(a) == n and all(type(z) is int and z in [0, 1] for z in a), "draws")
        demand(math.fsum(b)/n == row["mean_bpb"] and sum(a)/n == row["accuracy"], "means")
    demand(len({row["checkpoint_sha256"] for row in rows.values()}) == 4, "duplicate weights")
    demand(elapsed <= r["wall_s"] and (cpu or r["wall_s"] <= 2400), "time")
    values, results = check_claim(rows, r["gates"])
    demand(values == (r["gain"], r["flat_gap"], r["margin"]), "effects")
    demand(set(r["tests"]) == {"binding", "bpb"}, "tests")
    for key, (counts, p, h) in zip(("bpb", "binding"), results):
        t = r["tests"][key]
        demand(counts == (t["wins"], t["losses"], t["ties"]), "winner")
        demand((t["exact"], t["raw"]) == (str(p), float(p)), "raw p")
        demand((t["holm_exact"], t["holm6"]) == (str(h), float(h)), "Holm-6")
    verdict = "STAGE1_PASS" if all(r["gates"].values()) else "STAGE1_FAIL"
    demand(r["verdict"] == ("SMOKE_ONLY" if cpu else verdict), "verdict")


def faults(original, cpu, hashes, stream):
    caught = []

    def reject(label, test):
        try:
            test()
        except Invalid as exc:
            demand(str(exc) == label, f"unintended rejection {label} {exc}")
            caught.append(label)
        else:
            raise Invalid("escaped " + label)

    def plant(label, path, value):
        changed = copy.deepcopy(original)
        node = changed
        *keys, last = path.split("/")
        for key in keys:
            node = node[key]
        node[last] = value
        reject(label, lambda: audit(changed, cpu, hashes, stream))

    plant("hash", "hashes/manifest_c.json", "0"*64)
    plant("pre", "pre/508/diff", .000011)
    plant("post", "post/9/diff", .000011)
    plant("post", "post/10/same_argmax", False)
    plant("parity", "chunk_diff", .00002)
    plant("FLOP ratio", "ratios/measured_flops", 1.11)
    plant("throttle", "nvml/throttle_or", 0xc8)
    plant("Xid", "nvml/xids", [79])
    plant("exit VRAM", "allocated_exit", 1)
    plant("nonfinite", "arms/candidate/final_loss", math.nan)
    plant("nonfinite", "arms/static_haar/train_wall_s", math.inf)
    plant("docs", "arms/candidate/bpb", [1.0]*599)
    plant("draws", "arms/additive_memory/binding", [0]*601)
    plant("training stream", "arms/static_haar/train_sha256", "a"*64)
    plant("Holm-6", "tests/binding/holm6", .02 if original["tests"]["binding"]["holm6"] != .02 else 1)
    plant("verdict", "verdict", "STAGE1_FAIL" if original["verdict"] != "STAGE1_FAIL" else "STAGE1_PASS")
    test = original["tests"]["bpb"]
    if test["wins"] != test["losses"]:
        changed = copy.deepcopy(original)
        changed["tests"]["bpb"].update(wins=test["losses"], losses=test["wins"])
        reject("winner", lambda: audit(changed, cpu, hashes, stream))
    else:
        plant("winner", "tests/bpb/wins", test["wins"]+1)
    # Exercise each threshold in isolation, even on a scientifically negative replay.
    base = {k: dict(bpb=[1.0]*600, binding=[0]*600) for k in NAMES}
    base["static_haar"]["bpb"] = [1.05]*600
    base["candidate"]["binding"] = [1]*570+[0]*30
    base["additive_memory"]["binding"] = [1]*420+[0]*180
    good = dict.fromkeys(["bpb_holm", "binding_holm", "gain", "gap", "accuracy", "margin"], True)
    check_claim(base, good)
    for gate, arm, field, values in [
        ("gain", 1, "bpb", [1.01]*600),
        ("gap", 3, "bpb", [.98]*600),
        ("accuracy", 0, "binding", [1]*539+[0]*61),
        ("margin", 2, "binding", [1]*511+[0]*89),
        ("bpb_holm", 1, "bpb", [1.1]*300+[.99]*300),
    ]:
        mutated = copy.deepcopy(base)
        mutated[NAMES[arm]][field] = values
        reject("quality:"+gate, lambda: check_claim(mutated, good))
    return len(caught)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("replay", type=Path)
    parser.add_argument("--allow-smoke", action="store_true")
    parser.add_argument("--wiki", type=Path, default=Path.home()/"hf-releases/cache/wiki.train.raw")
    args = parser.parse_args()
    path = args.replay
    seal = sha(path)
    demand(path.with_suffix(".sha256").read_text().split() == [seal, path.name], "replay seal")
    record = read(path)
    cpu = record["config"]["device"] == "cpu"
    demand(not cpu or args.allow_smoke, "smoke not authorized")
    pinned = dict(PINS)
    for file, expected in PINS.items():
        demand(sha(args.wiki if file == "wiki.train.raw" else HERE/file) == expected, "local "+file)
    for name in ("train_eval_hermitian_weft_s1.py", "cloud_run_c.sh"):
        pinned[name] = sha(HERE/name)
    for source in (Path(__file__), HERE/"train_eval_hermitian_weft_s1.py"):
        demand(not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(source.read_bytes()))),
               "bare assertion")
    stream = train_digest(args.wiki, 4 if cpu else 1024)
    audit(record, cpu, pinned, stream)
    for arm, info in record["arms"].items():
        demand(sha(path.parent/(arm+".pt")) == info["checkpoint_sha256"], "checkpoint file")
        demand(read(path.parent/(arm+"_metrics.json")) == info, "arm file")
        train = read(path.parent/(arm+"_train.json"))
        demand(train == {k:v for k,v in info.items() if k not in (
            "bpb","binding","mean_bpb","accuracy","eval_wall_s","eval_peak_bytes")}, "training file")
    count = faults(record, cpu, pinned, stream)
    demand(count >= 14, "fault coverage")
    print(f"R4 PASS replay={seal} verdict={record['verdict']} Assert=0 faults={count}/{count}")
    for key, result in sorted(record["tests"].items()):
        print(key, result["wins"], result["losses"], result["ties"], result["raw"], result["holm6"])


if __name__ == "__main__":
    main()
