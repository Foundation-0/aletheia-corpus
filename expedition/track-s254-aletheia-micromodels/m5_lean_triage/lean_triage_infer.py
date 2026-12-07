#!/usr/bin/env python3
"""M5b aletheia-lean-triage clean CPU inference CLI (Track S254 / EXP-Q122).

Loads the INT8 weight-only checkpoint through train_lean_triage.load_model: config.json is
itself SHA-256 verified against SHA256SUMS (vocab/IDF/scaler tampering outside the meta keys
fails closed), the checkpoint hash is cross-checked against BOTH config.json and SHA256SUMS,
and embedded meta vs config, so a joint checkpoint+config swap fails closed; O_NOFOLLOW,
capped reads. Parses theorem
signatures with the frozen M5a builder (proof bodies never emitted), featurizes with the
train-fit vocab/scalers shipped in config.json, and emits strict JSON: per-theorem
proof_tier / tactic_family / proof_lines / route + confidence + latency, model_sha256.
Inputs: --lean-file <path> | --stdin | --self-test. R5 proof-term-leaked goals are
flagged and forced to UNCERTAIN. Zero bare asserts, zero raw home paths emitted.
Advisory only: the Tier-0 Lean kernel remains the sole accept authority.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch

import build_lean_corpus as blc
import train_lean_triage as tlt

torch.set_num_threads(4)
MAX_INPUT_BYTES = 1_000_000
MAX_THEOREMS = 4000
SELF_TEST_SRC = (
    "theorem triage_trivial (n : Nat) : n + 0 = n := by simp\n"
    "theorem triage_medium (a b : Nat) (h : a <= b) : a + 1 <= b + 1 := by\n"
    "  omega\n"
    "theorem triage_hard (n : Nat) : Finset.sum (Finset.range n) (fun i => i) = n * (n - 1) / 2 := by\n"
    "  induction n with\n"
    "  | zero => simp\n"
    "  | succ k ih => simp_all [Finset.sum_range_succ, Nat.succ_eq_add_one]; ring\n"
)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def redact(msg: str) -> str:
    return re.sub(r"/home/[^\s\"',:]*", "$HOME/<redacted>", str(msg))


def safe_read(path: str, cap: int = MAX_INPUT_BYTES) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, "input too large (cap %d bytes)" % cap)
    return raw


def triage(model, cfg, meta, decls):
    tau = float(cfg["route_tau"])
    out, lat = [], []
    for d in decls:
        t1 = time.perf_counter()
        xb, xb1 = tlt.featurize_text(d["goal_text"], cfg)
        x = xb1 if cfg["promoted"] == "B1_tfidf_linear" else xb
        pt, pf, pl = tlt.predict(model, x)
        pt, pf = np.round(pt, 6), np.round(pf, 6)
        ti, fi = int(pt.argmax(1)[0]), int(pf.argmax(1)[0])
        leak = bool(tlt.r5_leak(d["goal_text"]))
        route = int(tlt.route_pred(pt, tau)[0])
        if leak:
            route = 2
        ms = (time.perf_counter() - t1) * 1000.0
        lat.append(ms)
        out.append({
            "theorem_name": d["theorem_name"], "full_name": d["full_name"],
            "goal_sha256": tlt.sha(d["goal_text"].encode("utf-8")),
            "proof_tier": tlt.TIERS[ti], "p_tier": pt[0].tolist(), "tier_confidence": float(pt[0][ti]),
            "tactic_family": tlt.FAMS[fi], "p_family": pf[0].tolist(),
            "proof_lines_log1p_pred": round(float(pl[0]), 6),
            "proof_lines_pred": round(float(np.expm1(pl[0])), 3),
            "route": tlt.ROUTES[route], "r5_goal_leak": leak, "latency_ms": round(ms, 4),
        })
    return out, lat


def emit(obj) -> None:
    print(json.dumps(obj, sort_keys=True))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="aletheia-lean-triage CPU inference (advisory only)")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--lean-file", help="path to a .lean source file")
    g.add_argument("--stdin", action="store_true", help="read Lean source from stdin")
    g.add_argument("--self-test", action="store_true", help="real forward-pass probe on a built-in snippet")
    ap.add_argument("--model-dir", help="override export directory (verification use)")
    a = ap.parse_args(argv)
    try:
        t0 = time.perf_counter()
        model, cfg, meta, h = tlt.load_model(a.model_dir)
        source_file = None
        if a.self_test:
            src, source = SELF_TEST_SRC, "self-test"
        elif a.stdin:
            src = sys.stdin.read(MAX_INPUT_BYTES + 1)
            check(len(src.encode("utf-8")) <= MAX_INPUT_BYTES, "stdin too large (cap %d bytes)" % MAX_INPUT_BYTES)
            source = "stdin"
        else:
            src = safe_read(a.lean_file).decode("utf-8")
            source, source_file = "lean-file", Path(a.lean_file).name
        decls = blc.parse_file(blc.strip_comments(src))
        check(len(decls) <= MAX_THEOREMS, "too many theorems (cap %d)" % MAX_THEOREMS)
        ths, lat = triage(model, cfg, meta, decls)
        payload = {
            "schema_version": meta["schema_version"], "source": source, "source_file": source_file,
            "model_sha256": h, "promoted": meta["promoted"], "promoted_seed": meta["promoted_seed"],
            "route_tau": meta["route_tau"], "corpus_sha256": meta["corpus_sha256"],
            "n_theorems": len(ths), "theorems": ths,
            "summary": {
                "tier_counts": {t: sum(1 for x in ths if x["proof_tier"] == t) for t in tlt.TIERS},
                "family_counts": {f: sum(1 for x in ths if x["tactic_family"] == f) for f in tlt.FAMS},
                "route_counts": {r: sum(1 for x in ths if x["route"] == r) for r in tlt.ROUTES},
                "n_r5_goal_leak": sum(1 for x in ths if x["r5_goal_leak"]),
                "n_uncertain": sum(1 for x in ths if x["route"] == "UNCERTAIN"),
            },
            "latency_ms": {"p50": round(float(np.percentile(lat, 50)), 4) if lat else 0.0,
                           "p99": round(float(np.percentile(lat, 99)), 4) if lat else 0.0,
                           "total": round((time.perf_counter() - t0) * 1000.0, 3)},
            "advisory_only": True, "accept_authority": "Tier-0 Lean kernel", "gpu": 0,
        }
        if a.self_test:
            sums_ok = all(abs(sum(x["p_tier"]) - 1.0) < 1e-4 and abs(sum(x["p_family"]) - 1.0) < 1e-4 for x in ths)
            routes_ok = all(x["route"] in tlt.ROUTES for x in ths)
            finite = all(np.isfinite(x["p_tier"]).all() and np.isfinite(x["proof_lines_pred"]) for x in ths)
            check(len(ths) == 3, "self-test expected 3 parsed theorems, got %d" % len(ths))
            check(sums_ok and routes_ok and finite, "self-test forward-pass probe invalid")
            payload["self_test"] = {"prob_sums_ok": sums_ok, "routes_valid": routes_ok, "finite": finite,
                                    "n_parsed": len(ths), "passed": True}
    except Exception as exc:  # fail-closed: any load/parse/size/SHA defect -> rc 1, no predictions
        emit({"error": redact(exc), "fail_closed": True, "advisory_only": True, "gpu": 0})
        return 1
    emit(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
