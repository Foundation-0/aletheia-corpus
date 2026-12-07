#!/usr/bin/env python3
"""
Preregistered S146-G1..G3 Evaluation Harness for Track S146 (`EXP-Q36a`, `PREREG-W19`).

Evaluates 4 retrieval architectures on the exact held-out 48-case dataset
(24 verified cross-era/cross-lingual operator bridges with English disciplinary
nouns stripped + 24 adversarial lexical-smuggling decoys):
  - Arm 1: BM25-only (SQLite FTS5 sparse baseline)
  - Arm 2: Dense-only (100%-local intfloat/multilingual-e5-small int16 cosine)
  - Arm 3: Stage-1 Graph+BM25 (pure-stdlib FTS5 + exact Fraction 2-hop PPR + Stage-3 Gate)
  - Arm 4: 2-Stage Hybrid RRF + 2-Hop Graph PPR + Stage-3 ANTI_SMUGGLE_GATE (Full System)

All accuracy/MRR/rejection metrics are computed in exact `fractions.Fraction`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any


EXP_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = EXP_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import epistemic_rag_graph as erg  # noqa: E402


def _pct_str(q: Fraction) -> str:
    scaled = (q * 10000)
    bp = scaled.numerator // scaled.denominator
    return f"{bp // 100}.{bp % 100:02d}%"


def _eval_arm(
    db_path: Path,
    positives: list[dict[str, Any]],
    decoys: list[dict[str, Any]],
    query_vecs: dict[str, tuple[int, ...]],
    *,
    mode: str,
    verify_operators: bool,
) -> dict[str, Any]:
    hit_at_5 = 0
    mrr_sum = Fraction(0, 1)
    true_retained = 0
    latencies_us: list[int] = []
    per_pos: list[dict[str, Any]] = []

    for item in positives:
        qid = item["id"]
        expected = set(item["expected_targets"])
        res = erg.query_rag_sqlite(
            db_path,
            item["query"],
            mode=mode,
            top_k=5,
            query_vec=query_vecs.get(qid) if mode in ("hybrid", "dense") else None,
            verify_operators=verify_operators,
        )
        latencies_us.append(int(res["elapsed_us"]))
        hits = res["hits"]
        hit_ids = [h["id"] for h in hits]
        rank_found: int | None = None
        for idx, hid in enumerate(hit_ids, start=1):
            if hid in expected:
                rank_found = idx
                break
        if rank_found is not None:
            hit_at_5 += 1
            mrr_sum += Fraction(1, rank_found)
        if len(res["verified_hits"]) > 0 or len(res["candidates_needing_proof"]) > 0:
            true_retained += 1
        per_pos.append({
            "id": qid,
            "rank_found": rank_found,
            "top3": hit_ids[:3],
            "top1_gate": hits[0]["gate_status"] if hits else "NONE",
            "extracted_ops": res["extracted_operators"],
        })

    decoys_rejected = 0
    per_decoy: list[dict[str, Any]] = []
    for item in decoys:
        qid = item["id"]
        res = erg.query_rag_sqlite(
            db_path,
            item["query"],
            mode=mode,
            top_k=5,
            query_vec=query_vecs.get(qid) if mode in ("hybrid", "dense") else None,
            verify_operators=verify_operators,
        )
        latencies_us.append(int(res["elapsed_us"]))
        # A decoy is cleanly rejected when Stage-3 gate blocks ALL verified hits & proof candidates.
        is_rejected = (len(res["verified_hits"]) == 0 and len(res["candidates_needing_proof"]) == 0)
        if is_rejected:
            decoys_rejected += 1
        per_decoy.append({
            "id": qid,
            "category": item["category"],
            "rejected": is_rejected,
            "smuggle_flags": res["query_smuggle_flags"],
            "verified_count": len(res["verified_hits"]),
            "candidate_count": len(res["candidates_needing_proof"]),
        })

    n_pos = len(positives)
    n_dec = len(decoys)
    recall5 = Fraction(hit_at_5, n_pos)
    mrr = mrr_sum / n_pos
    retention = Fraction(true_retained, n_pos)
    decoy_rej = Fraction(decoys_rejected, n_dec)
    lat_sorted = sorted(latencies_us)
    med_us = lat_sorted[len(lat_sorted) // 2]
    p95_us = lat_sorted[min(len(lat_sorted) - 1, (95 * len(lat_sorted)) // 100)]

    return {
        "mode": mode,
        "verify_operators": verify_operators,
        "hits_at_5": hit_at_5,
        "total_positives": n_pos,
        "recall_at_5_q": erg.format_rational(recall5),
        "recall_at_5_pct": _pct_str(recall5),
        "mrr_q": erg.format_rational(mrr),
        "mrr_pct": _pct_str(mrr),
        "true_bridge_retained": true_retained,
        "true_bridge_retention_q": erg.format_rational(retention),
        "true_bridge_retention_pct": _pct_str(retention),
        "decoys_rejected": decoys_rejected,
        "total_decoys": n_dec,
        "decoy_rejection_q": erg.format_rational(decoy_rej),
        "decoy_rejection_pct": _pct_str(decoy_rej),
        "median_latency_us": med_us,
        "p95_latency_us": p95_us,
        "per_positive": per_pos,
        "per_decoy": per_decoy,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Track S146 Preregistered Benchmark (S146-G1..G3)")
    parser.add_argument("--db-path", default=str(EXP_ROOT / "cartography" / "epistemic_rag.sqlite"))
    parser.add_argument("--dataset", default=str(Path(__file__).resolve().parent / "s146_benchmark_dataset.json"))
    parser.add_argument("--dense-backend", default="multilingual-e5-small")
    parser.add_argument("--out-cert", default=str(Path(__file__).resolve().parent / "s146_eval_certificate.json"))
    args = parser.parse_args(argv)

    db_path = Path(args.db_path)
    dataset = json.loads(Path(args.dataset).read_text(encoding="utf-8"))
    positives = dataset["positive_bridges"]
    decoys = dataset["adversarial_decoys"]

    db_ver = erg.verify_rag_sqlite(db_path)
    all_items = positives + decoys
    q_texts = [item["query"] for item in all_items]
    t0 = time.perf_counter()
    dim, vecs = erg.encode_texts_local(q_texts, args.dense_backend, is_query=True)
    embed_ms = int((time.perf_counter() - t0) * 1000)
    query_vecs = {item["id"]: vec for item, vec in zip(all_items, vecs)}

    arm_bm25 = _eval_arm(db_path, positives, decoys, query_vecs, mode="bm25", verify_operators=False)
    arm_dense = _eval_arm(db_path, positives, decoys, query_vecs, mode="dense", verify_operators=False)
    arm_stage1 = _eval_arm(db_path, positives, decoys, query_vecs, mode="stage1", verify_operators=True)
    arm_hybrid = _eval_arm(db_path, positives, decoys, query_vecs, mode="hybrid", verify_operators=True)

    r5_bm25 = erg.parse_rational_str(arm_bm25["recall_at_5_q"])
    r5_hybrid = erg.parse_rational_str(arm_hybrid["recall_at_5_q"])
    mrr_dense = erg.parse_rational_str(arm_dense["mrr_q"])
    mrr_hybrid = erg.parse_rational_str(arm_hybrid["mrr_q"])
    decoy_rej = erg.parse_rational_str(arm_hybrid["decoy_rejection_q"])
    true_ret = erg.parse_rational_str(arm_hybrid["true_bridge_retention_q"])

    delta_r5_vs_bm25 = r5_hybrid - r5_bm25
    delta_mrr_vs_dense = mrr_hybrid - mrr_dense

    g1_pass = (
        r5_hybrid >= Fraction(85, 100)
        and delta_r5_vs_bm25 >= Fraction(15, 100)
        and delta_mrr_vs_dense >= Fraction(10, 100)
    )
    g2_pass = decoy_rej >= Fraction(90, 100) and true_ret >= Fraction(90, 100)
    g3_pass = bool(db_ver["verified"]) and arm_stage1["p95_latency_us"] < 200_000

    cert: dict[str, Any] = {
        "schema_version": "aletheia.track_s146.eval_certificate.v1",
        "built_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "dense_backend": args.dense_backend,
        "dense_dim": dim,
        "batch_48_query_embed_ms": embed_ms,
        "db_verification": db_ver,
        "gates": {
            "S146_G1_cross_tradition_recall": {
                "passed": g1_pass,
                "hybrid_recall_at_5_q": erg.format_rational(r5_hybrid),
                "hybrid_recall_at_5_pct": _pct_str(r5_hybrid),
                "bm25_recall_at_5_q": erg.format_rational(r5_bm25),
                "bm25_recall_at_5_pct": _pct_str(r5_bm25),
                "delta_recall_vs_bm25_q": erg.format_rational(delta_r5_vs_bm25),
                "delta_recall_vs_bm25_pct": _pct_str(delta_r5_vs_bm25),
                "hybrid_mrr_q": erg.format_rational(mrr_hybrid),
                "hybrid_mrr_pct": _pct_str(mrr_hybrid),
                "dense_mrr_q": erg.format_rational(mrr_dense),
                "dense_mrr_pct": _pct_str(mrr_dense),
                "delta_mrr_vs_dense_q": erg.format_rational(delta_mrr_vs_dense),
                "delta_mrr_vs_dense_pct": _pct_str(delta_mrr_vs_dense),
            },
            "S146_G2_anti_smuggling_precision": {
                "passed": g2_pass,
                "decoy_rejection_q": erg.format_rational(decoy_rej),
                "decoy_rejection_pct": _pct_str(decoy_rej),
                "true_bridge_retention_q": erg.format_rational(true_ret),
                "true_bridge_retention_pct": _pct_str(true_ret),
            },
            "S146_G3_hygiene_and_latency": {
                "passed": g3_pass,
                "stage1_median_latency_us": arm_stage1["median_latency_us"],
                "stage1_p95_latency_us": arm_stage1["p95_latency_us"],
                "hybrid_cached_median_latency_us": arm_hybrid["median_latency_us"],
                "hybrid_cached_p95_latency_us": arm_hybrid["p95_latency_us"],
            },
        },
        "overall_verdict": "CONFIRMED" if (g1_pass and g2_pass and g3_pass) else "PARTIAL",
        "arms": {
            "bm25_only": arm_bm25,
            "dense_only": arm_dense,
            "stage1_graph_bm25": arm_stage1,
            "hybrid_rrf_graph_gate": arm_hybrid,
        },
    }
    canon = json.dumps(cert, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    cert["certificate_sha256"] = hashlib.sha256(canon).hexdigest()

    out_path = Path(args.out_cert)
    out_path.write_text(json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")

    summary = {
        "overall_verdict": cert["overall_verdict"],
        "certificate_sha256": cert["certificate_sha256"],
        "gates": cert["gates"],
        "stage1_summary": {
            k: arm_stage1[k]
            for k in ("recall_at_5_pct", "mrr_pct", "decoy_rejection_pct", "true_bridge_retention_pct", "median_latency_us", "p95_latency_us")
        },
        "hybrid_misses": [p for p in arm_hybrid["per_positive"] if p["rank_found"] is None],
        "decoy_leaks": [d for d in arm_hybrid["per_decoy"] if not d["rejected"]],
    }
    sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
