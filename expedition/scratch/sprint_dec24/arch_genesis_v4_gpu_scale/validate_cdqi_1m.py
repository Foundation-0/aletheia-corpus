"""Standard-library evidence replay. Only a complete finalized artifact can pass."""

import argparse
import json
import math
import re
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from statistics import median

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cdqi_1m_protocol import (
    ALL,
    ARMS,
    COUNTS,
    DECODE,
    IGNORE,
    LENGTHS,
    PARAMS,
    PTQ,
    SAMPLES,
    SEEDS,
    TASKS,
    canonical,
    require,
    rows,
)
from pre_audit_cdqi_1m import seal, signed_pass

TRAIN_HASH = {
    370: "e4e4fd5837d15024c4c948e771aba1b9b9d4247bf672256c7ead6713606e1de7",
    371: "1bf528e28b15f5723ac26f8aff1288d44830d940f7e3dfbe9dc878da60ab7427",
}
LR_HASH = "c1f7db21f3c69c6ad4a5a0bcffd175615d6f04a9b21ca9d8ed89f1d826c6a4ac"
TOKENS = 1536 * 16 * 128
GPU = "NVIDIA GeForce RTX 3080 Laptop GPU"


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate field")
    return obj


def number(s):
    v = float(s)
    require(math.isfinite(v), "nonfinite")
    return v


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique, parse_float=number, parse_constant=number)


def fields(obj, keys):
    require(type(obj) is dict and set(obj) == set(keys), "field coverage")


def integer(v, low, high):
    require(type(v) is int and low <= v <= high, "integer range")
    return v


def real(v, low=0, high=1e20):
    require(type(v) in (float, int) and math.isfinite(v) and low <= v <= high, "real range")
    return v


def match(v, expected):
    require(math.isclose(real(v, -1e20), expected, rel_tol=1e-12, abs_tol=1e-12), "inconsistent metric")


def energy(e, tokens):
    fields(
        e,
        [
            "nvml_avg_power_w",
            "energy_j_per_tok",
            "energy_tok_per_j",
            "energy_wh_run",
            "seconds",
            "tokens",
            "samples",
            "max_gap_s",
            "peak_mib",
        ],
    )
    integer(e["tokens"], tokens, tokens)
    seconds = real(e["seconds"], 1e-6, 14400)
    gap = real(e["max_gap_s"], 1e-9, 1)
    count = integer(e["samples"], 2, 10000000)
    require(gap < 1 and seconds <= gap * (count - 1) + 1e-6 and count >= seconds * 10, "sampling")
    j = real(e["nvml_avg_power_w"], 0.001, 1000) * seconds
    match(e["energy_wh_run"], j / 3600)
    match(e["energy_j_per_tok"], j / tokens)
    match(e["energy_tok_per_j"], tokens / j)
    return real(e["peak_mib"], 0.001) < 5632


@lru_cache(None)
def labels(seed, n, task):
    return [[t for t in y if t != IGNORE] for _, y in rows(seed, n, task)]


def evaluate(rec, seed, dense=None):
    fields(rec, map(str, LENGTHS))
    for key, r in rec.items():
        fields(r, ["tasks", "macro"] + ([] if dense is None else ["signal", "noise", "sqnr_db", "drop_pp"]))
        fields(r["tasks"], TASKS)
        vals = []
        for task in TASKS:
            ev = r["tasks"][task]
            fields(ev, ["pred", "accuracy", "shuffled"])
            pred = ev["pred"]
            require(
                type(pred) is list
                and len(pred) == SAMPLES
                and all(type(p) is list and len(p) == COUNTS[task] for p in pred),
                "prediction shape",
            )
            true = labels(seed, int(key), task)
            for shift, field in enumerate(("accuracy", "shuffled")):
                hits = sum(
                    integer(v, 0, 31) == true[i - shift][j]
                    for i, row in enumerate(pred)
                    for j, v in enumerate(row)
                )
                match(ev[field], hits / (SAMPLES * COUNTS[task]))
            vals.append(ev["accuracy"])
        match(r["macro"], sum(vals) / 4)
        if dense is not None:
            match(r["drop_pp"], 100 * (dense[key]["macro"] - r["macro"]))
            match(r["sqnr_db"], 10 * math.log10(real(r["signal"], 1e-30) / real(r["noise"], 1e-30)))


def certificate(rec, arm):
    fields(rec, [f"{i}.{p}_proj" for i in range(5) for p in ("down", "out")])
    good = True
    for name, c in rec.items():
        down = "down_" in name
        fields(
            c,
            [
                "edge",
                "rows",
                "k",
                "s_l1",
                "single",
                "l2_sq",
                "l1_fails",
                "l2_fails",
                "uncertified",
                "rows_sha256",
            ]
            + (["stress"] if down else []),
        )
        k = (323 if arm in ARMS[:2] else 320) if down else 128
        edge = "RMS_SwiGLU" if down else "RMS_values"
        if arm == "cdqi":
            edge = "CB64" if down else "convex_heads"
        elif arm == "qwen4_hd" and not down and name[0] != "3":
            edge = "head_RMS"
        require(c["edge"] == edge, "certificate edge")
        integer(c["k"], k, k)
        integer(c["rows"], 128, 128)
        require(re.fullmatch("[0-9a-f]{64}", c["rows_sha256"]), "row digest")
        require(all(type(c[f]) is str for f in ("s_l1", "single", "l2_sq")), "rational maxima")
        l1, single, sq = map(Fraction, (c["s_l1"], c["single"], c["l2_sq"]))
        a, b, m = [integer(c[f], 0, 128) for f in ("l1_fails", "l2_fails", "uncertified")]
        require(
            l1 >= single >= 0 and sq >= 0 and max(0, a + b - 128) <= m <= min(a, b), "certificate coverage"
        )
        require(
            (a == 0) == (l1 < 32768 and single < 32768)
            and (b == 0) == (sq < (32768 - Fraction(k, 131072)) ** 2),
            "certificate comparison",
        )
        if arm == "cdqi":
            good &= a == b == 0
        if down:
            stress = c["stress"]
            fields(stress, ["peak_q16", "overflow_rows"])
            peak = integer(stress["peak_q16"], 0, 10**40)
            count = integer(stress["overflow_rows"], 0, 128)
            require((peak >= 32768 * 65536) == (count > 0), "stress comparison")
            if arm == "cdqi":
                good &= count == 0
    return good


def wd_gate(wd, arm):
    fields(wd, map(str, DECODE))
    good = True
    for key, r in wd.items():
        fields(
            r, ["dense_ms", "sparse_ms", "index_ms", "speedup", "checks", "max_logit_error", "same_argmax"]
        )
        real(r["index_ms"], 1e-12)
        for timings in (r["dense_ms"], r["sparse_ms"]):
            require(type(timings) is list and len(timings) == 5, "decode repeats")
            for x in timings:
                real(x, 1e-12)
        match(r["speedup"], median(r["dense_ms"]) / median(r["sparse_ms"]))
        require(type(r["same_argmax"]) is bool, "decode agreement")
        good &= r["same_argmax"] and real(r["max_logit_error"]) <= 0.5
        require(
            type(r["checks"]) is list and len(r["checks"]) == (1 if arm == "qwen4_hd" else 5), "WD layers"
        )
        if arm == "cdqi":
            good &= any(c["pruned"] > 0 for c in r["checks"])
        for check in r["checks"]:
            fields(check, ["clusters", "pruned", "violations"])
            total = int(key) // 4
            integer(check["clusters"], total, total)
            integer(check["pruned"], 0, total)
            good &= integer(check["violations"], 0, 2 * total + 4) == 0
    return good


def replay(doc):
    fields(
        doc,
        [
            "schema",
            "run_id",
            "gpu",
            "uuid",
            "seal",
            "signature",
            "records",
            "status",
            "finalized",
            "run_energy",
            "post_exit_mib",
            "guard_rc",
            "gates",
        ],
    )
    require(doc["schema"] == "cdqi-1m-v1" and doc["gpu"] == GPU and doc["finalized"] is True, "finalization")
    require(
        re.fullmatch(r"GPU-[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}", doc["uuid"]), "GPU identity"
    )
    require(re.fullmatch(r"[0-9]{8}T[0-9]{6}Z-[0-9]+-[0-9]+", doc["run_id"]), "run binding")
    for h in ("seal", "signature"):
        require(re.fullmatch(r"[a-f0-9]{64}", doc[h]), "hash format")
    integer(doc["guard_rc"], 0, 0)
    require(type(doc["records"]) is list and len(doc["records"]) == 12, "missing arm or seed")
    require(max(PARAMS.values()) * 1000 <= min(PARAMS.values()) * 1001, "parity")
    gates = dict.fromkeys(
        ["causal", "baseline_fit", "shuffled_null", "ane", "wd", "resource", "advantage", "w4", "mechanisms"],
        True,
    )
    gates["resource"] = (
        energy(doc["run_energy"], TOKENS * 12) and integer(doc["post_exit_mib"], 0, 100000) < 50
    )
    total_wh = []
    seconds = []
    for i, seed in enumerate(SEEDS):
        group = {}
        for arm, r in zip(ALL if i == 0 else ALL[::-1], doc["records"][6 * i : 6 * i + 6], strict=True):
            fields(
                r,
                ["arm", "seed", "parameters", "training", "leaks", "memory", "dense"]
                + (["ane", "ptq", "wd"] if arm in ARMS else []),
            )
            group[arm] = r
            require(r["arm"] == arm and type(r["seed"]) is int and r["seed"] == seed, "arm order")
            integer(r["parameters"], PARAMS[arm], PARAMS[arm])
            tr = r["training"]
            fields(tr, ["steps", "examples", "data_sha256", "lr_sha256", "last_loss", "energy"])
            integer(tr["steps"], 1536, 1536)
            integer(tr["examples"], 24576, 24576)
            require(tr["data_sha256"] == TRAIN_HASH[seed] and tr["lr_sha256"] == LR_HASH, "training stream")
            real(tr["last_loss"])
            gates["resource"] &= energy(tr["energy"], TOKENS)
            total_wh.append(tr["energy"]["energy_wh_run"])
            seconds.append(tr["energy"]["seconds"])
            m = r["memory"]
            fields(
                m, ["peak_mib", "allocated_mib", "reserved_mib", "residual_bytes", "residual_reserved_mib"]
            )
            require(
                real(m["allocated_mib"], 0.001) <= real(m["reserved_mib"])
                and tr["energy"]["peak_mib"] <= real(m["peak_mib"]) <= doc["run_energy"]["peak_mib"],
                "VRAM hierarchy",
            )
            gates["resource"] &= (
                m["reserved_mib"] <= 4608
                and m["peak_mib"] < 5632
                and integer(m["residual_bytes"], 0, 2**40) == 0
                and real(m["residual_reserved_mib"]) < 50
            )
            require(type(r["leaks"]) is list and len(r["leaks"]) == 3, "leak probes")
            for leak in r["leaks"]:
                gates["causal"] &= real(leak) == 0
            evaluate(r["dense"], seed)
            if arm in ARMS:
                gates["baseline_fit"] &= r["dense"]["128"]["macro"] >= 0.50
                gates["ane"] &= certificate(r["ane"], arm)
                gates["wd"] &= wd_gate(r["wd"], arm)
                fields(r["ptq"], PTQ)
                for mode in PTQ:
                    evaluate(r["ptq"][mode], seed, r["dense"])
                    for n in map(str, LENGTHS):
                        match(r["ptq"][mode][n]["signal"], r["ptq"][PTQ[0]][n]["signal"])
            for ev in r["dense"].values():
                for task, v in ev["tasks"].items():
                    gates["shuffled_null"] &= v["shuffled"] <= (0.35 if task == "state" else 0.10)
        for n in ("1024", "2048"):
            ref = group["cdqi"]["dense"][n]
            best = max(group[a]["dense"][n]["macro"] for a in ARMS[:-1])
            gates["advantage"] &= ref["macro"] - best >= 0.10 - 1e-12
            w4 = group["cdqi"]["ptq"]["W4-H64"][n]
            gates["w4"] &= w4["drop_pp"] < 2 and w4["macro"] > 0.98 * ref["macro"]
            for ctrl, task in (("no_csot", "overwrite"), ("no_delay", "induction")):
                gates["mechanisms"] &= (
                    ref["tasks"][task]["accuracy"] > group[ctrl]["dense"][n]["tasks"][task]["accuracy"]
                )
    require(
        doc["run_energy"]["energy_wh_run"] >= math.fsum(total_wh)
        and doc["run_energy"]["seconds"] >= math.fsum(seconds),
        "run energy coverage",
    )
    return gates


def validate(doc, manifest, signature):
    require(doc["seal"] == manifest and doc["signature"] == signature, "G4 evidence binding")
    gates = replay(doc)
    require(
        canonical(gates) == canonical(doc["gates"])
        and doc["status"] == ("PASS" if all(gates.values()) else "KILL"),
        "verdict mismatch",
    )
    return doc["status"] == "PASS"


def finalize(doc, run_id, used):
    require(
        doc["status"] == "PENDING"
        and doc["finalized"] is False
        and doc["run_id"] == run_id
        and not set(doc).intersection(("guard_rc", "post_exit_mib", "gates")),
        "stale or finalized",
    )
    doc.update(finalized=True, guard_rc=0, post_exit_mib=used, gates={})
    doc["gates"] = replay(doc)
    doc["status"] = "PASS" if all(doc["gates"].values()) else "KILL"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--run-id")
    parser.add_argument("--used", type=int)
    parser.add_argument("--finalize", type=Path)
    args = parser.parse_args()
    manifest = seal()
    signature = signed_pass(args.report, manifest)
    doc = load(args.file)
    if args.finalize:
        finalize(doc, args.run_id, args.used)
    ok = validate(doc, manifest, signature)
    if args.finalize:
        with args.finalize.open("x") as f:
            f.write(canonical(doc) + "\n")
    print(doc["status"], doc["gates"])
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
