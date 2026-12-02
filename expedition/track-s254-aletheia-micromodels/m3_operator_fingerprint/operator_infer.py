#!/usr/bin/env python3
"""M3b aletheia-operator-fingerprint clean CPU inference CLI (Track S254 / EXP-Q122).

Loads the INT8 weight-only checkpoint with SHA-256 + O_NOFOLLOW verification via
train_operator_v2.load_bundle, runs the promoted val-winner encoder (B1 linear
siamese / B2 domain-adv MLP / M3 residual-MLP) on CPU (CUDA_VISIBLE_DEVICES=""),
emits strict JSON. Pair mode (--text-a/--text-b):
cosine_sim, predicted_op_a/b, bridge_verdict, latency_ms, model_sha256. Retrieval
mode (--query): top-k train-index operator neighbours. Zero bare asserts, zero raw
home paths emitted, advisory only (Tier-0 audit-check vetoes).
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch

import train_operator_v2 as t2

torch.set_num_threads(4)
MAX_INPUT_BYTES = 1_000_000


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def embed_one(bundle: dict, text: str) -> dict:
    z, probs = t2.embed_texts(bundle, [text])
    return {"z": z[0], "op": int(probs[0].argmax()), "conf": float(probs[0].max())}


def bridge_verdict(cos: float, op_a: int, op_b: int, conf_a: float, conf_b: float, cal: dict) -> str:
    if conf_a < cal["op_conf_min"] or conf_b < cal["op_conf_min"]:
        return "UNCERTAIN"
    if cos >= cal["t_bridge"] and op_a == op_b:
        return "EXACT_BRIDGE"
    if cos >= cal["t_bridge"]:
        return "SMUGGLING_SUSPECT"
    if cos <= cal["t_unrelated"]:
        return "UNRELATED"
    return "UNCERTAIN"


def run_pair(bundle: dict, text_a: str, text_b: str) -> dict:
    t0 = time.perf_counter()
    a = embed_one(bundle, text_a)
    b = embed_one(bundle, text_b)
    cos = float(np.dot(a["z"], b["z"]))
    cal = bundle["meta"]["calibration"]
    verdict = bridge_verdict(cos, a["op"], b["op"], a["conf"], b["conf"], cal)
    latency = (time.perf_counter() - t0) * 1000.0
    classes = bundle["meta"]["classes"]
    return {"cosine_sim": round(cos, 6), "predicted_op_a": classes[a["op"]],
            "predicted_op_b": classes[b["op"]], "op_conf_a": round(a["conf"], 4),
            "op_conf_b": round(b["conf"], 4), "bridge_verdict": verdict,
            "latency_ms": round(latency, 3), "model_sha256": bundle["sha"],
            "advisory_only": True, "tier0_veto": "aletheia audit-check remains authoritative"}


def run_query(bundle: dict, query: str, topk: int) -> dict:
    t0 = time.perf_counter()
    q = embed_one(bundle, query)
    idx = bundle["index"]
    sim = idx["z"].numpy() @ q["z"]
    order = np.argsort(-sim, kind="mergesort")[:topk]
    classes = bundle["meta"]["classes"]
    results = [{"rank": r + 1, "source_id": idx["sources"][int(i)],
                "operator_class": classes[int(idx["ops"][int(i)])],
                "cosine_sim": round(float(sim[int(i)]), 6)} for r, i in enumerate(order)]
    latency = (time.perf_counter() - t0) * 1000.0
    return {"query_op_pred": classes[q["op"]], "query_op_conf": round(q["conf"], 4),
            "topk": results, "latency_ms": round(latency, 3), "model_sha256": bundle["sha"],
            "advisory_only": True, "tier0_veto": "aletheia audit-check remains authoritative"}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="aletheia-operator-fingerprint CPU inference (advisory)")
    ap.add_argument("--text-a", type=str, default=None)
    ap.add_argument("--text-b", type=str, default=None)
    ap.add_argument("--query", type=str, default=None)
    ap.add_argument("--topk", type=int, default=5)
    ap.add_argument("--model-dir", type=str, default=None)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    check(1 <= args.topk <= 50, "topk must be in [1,50]")
    bundle = t2.load_bundle(args.model_dir or t2.REL)
    if args.self_test:
        print(json.dumps({"status": "ready", "model_sha256": bundle["sha"], "arch": bundle["arch"],
                          "params": bundle["meta"]["params"], "d_out": bundle["meta"]["d_out"]},
                         sort_keys=True))
        return 0
    if args.query is not None:
        check(len(args.query.encode("utf-8")) <= MAX_INPUT_BYTES, "query too large")
        print(json.dumps(run_query(bundle, args.query, args.topk), sort_keys=True))
        return 0
    check(args.text_a is not None and args.text_b is not None,
          "provide --text-a and --text-b (pair mode) or --query (retrieval mode)")
    check(len(args.text_a.encode("utf-8")) <= MAX_INPUT_BYTES, "text-a too large")
    check(len(args.text_b.encode("utf-8")) <= MAX_INPUT_BYTES, "text-b too large")
    print(json.dumps(run_pair(bundle, args.text_a, args.text_b), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
