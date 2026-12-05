#!/usr/bin/env python3
"""Analyze 89-card braid_matcher + native C11 braid_hypergraph results for UNLOCK_FRONTIER §32."""
from __future__ import annotations

import ctypes
from fractions import Fraction
import json
from pathlib import Path
import sys

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(EXPEDITION_ROOT / "tools"))
sys.path.insert(0, str(EXPEDITION_ROOT / "scratch" / "sili_standby_accel"))

import braid_matcher as bm  # noqa: E402
import bench_native_kernels as bnk  # noqa: E402


def is_w4_p(cid: str) -> bool:
    return cid.startswith("portal:P472_") or cid.startswith("portal:P473_")


def main() -> int:
    cards = bm.load_card_store(EXPEDITION_ROOT / bm.DEFAULT_CARDS_REL)
    match_all = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_89_match_all.json").read_text())["payload"]
    resurrect = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_89_resurrect.json").read_text())["payload"]
    top5 = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_89_top5.json").read_text())["payload"]

    lib = bnk._load_braid_lib()
    comp = bnk.compile_cards_to_csr(cards)
    csr = comp["csr"]
    bit_to_haz = comp["bit_to_haz"]
    scards = comp["sorted_cards"]
    lids = comp["lock_ids"]

    p_cap, r_cap, u_cap, t_cap = 2048, 1024, 512, 4096
    p_buf = (bnk.BraidPairOut * p_cap)()
    r_buf = (bnk.BraidRejOut * r_cap)()
    u_buf = (ctypes.c_uint32 * u_cap)()
    t_buf = (bnk.BraidTripleOut * t_cap)()
    cnt = bnk.BraidCounts()
    rc = lib.braid_match_cpu(ctypes.byref(csr), 16, p_buf, p_cap, r_buf, r_cap, u_buf, u_cap, t_buf, t_cap, ctypes.byref(cnt))
    if rc != 0:
        raise RuntimeError(f"braid_match_cpu rc={rc}")

    c_triples = []
    for i in range(cnt.triplewise_count):
        tr = t_buf[i]
        q = Fraction(tr.ratio_num, tr.ratio_den)
        ka = scards[tr.key_card_a]["card_id"]
        kb = scards[tr.key_card_b]["card_id"]
        tc = scards[tr.target_card_idx]["card_id"]
        la = lids[tr.lock_a]
        lb = lids[tr.lock_b]
        hazs = list(bnk._decode_haz_mask(tr.haz_mask, bit_to_haz))
        c_triples.append({
            "ratio_q": f"{tr.ratio_num}/{tr.ratio_den}",
            "ratio_dec4": bm.q_decimal_4(q),
            "ratio_val": q,
            "pillars_count": tr.pillars_count,
            "deadline_priority": tr.deadline_priority,
            "keys": sorted((ka, kb)),
            "target": tc,
            "locks": sorted((la, lb)),
            "hazards": hazs,
        })
    c_triples.sort(key=lambda x: (-x["ratio_val"], -x["pillars_count"], -x["deadline_priority"], tuple(x["keys"]), x["target"], tuple(x["locks"])))

    pair_haz_hist: dict[str, int] = {}
    pair_di_count = 0
    for r in match_all["pairwise_matches"]:
        if r["di_hazards"]:
            pair_di_count += 1
        for h in r["di_hazards"]:
            hc = h["hazard_code"]
            pair_haz_hist[hc] = pair_haz_hist.get(hc, 0) + 1

    tri_haz_hist: dict[str, int] = {}
    tri_di_count = 0
    for r in c_triples:
        if r["hazards"]:
            tri_di_count += 1
        for hc in r["hazards"]:
            tri_haz_hist[hc] = tri_haz_hist.get(hc, 0) + 1

    rej_hist: dict[str, int] = {}
    for r in match_all["firewall_rejections"]:
        rc_code = r["reason_code"]
        rej_hist[rc_code] = rej_hist.get(rc_code, 0) + 1

    w4_pairs = [
        (idx + 1, r)
        for idx, r in enumerate(match_all["pairwise_matches"])
        if is_w4_p(r["key_card_id"]) or is_w4_p(r["target_card_id"])
    ]
    w4_triples = [
        (idx + 1, r)
        for idx, r in enumerate(c_triples)
        if is_w4_p(r["keys"][0]) or is_w4_p(r["keys"][1]) or is_w4_p(r["target"])
    ]
    w4_2hop = [
        (idx + 1, r)
        for idx, r in enumerate(match_all.get("transitive_2hop_matches", []))
        if is_w4_p(r.get("key_card_id", "")) or is_w4_p(r.get("bridge_card_id", "")) or is_w4_p(r.get("target_card_id", ""))
    ]

    out = {
        "summary": match_all["summary"],
        "c11_counts": {
            "cards_total": len(cards),
            "pairwise_count": int(cnt.pairwise_count),
            "triplewise_count": int(cnt.triplewise_count),
            "rejection_count": int(cnt.rejection_count),
            "unresolved_count": int(cnt.unresolved_count),
            "checksum_fnv1a": hex(cnt.checksum_fnv1a),
        },
        "di_breakdown": {
            "pair_di_count": pair_di_count,
            "pair_haz_hist": dict(sorted(pair_haz_hist.items(), key=lambda kv: (-kv[1], kv[0]))),
            "tri_di_count_all484": tri_di_count,
            "tri_haz_hist_all484": dict(sorted(tri_haz_hist.items(), key=lambda kv: (-kv[1], kv[0]))),
        },
        "firewall_rejection_hist": dict(sorted(rej_hist.items(), key=lambda kv: (-kv[1], kv[0]))),
        "w4_pairs_count": len(w4_pairs),
        "w4_pairs_top15": [
            {
                "overall_rank": rk,
                "q": r["smith_ev_over_cost_q"],
                "dec4": r["smith_ev_over_cost_dec4"],
                "key_card_id": r["key_card_id"],
                "key_id": r["key_id"],
                "target_card_id": r["target_card_id"],
                "lock_id": r["lock_id"],
                "cross_pillar": r["cross_pillar"],
                "di": [h["hazard_code"] for h in r["di_hazards"]],
            }
            for rk, r in w4_pairs[:15]
        ],
        "w4_triples_count": len(w4_triples),
        "w4_triples_top15": [
            {
                "overall_rank": rk,
                "q": r["ratio_q"],
                "dec4": r["ratio_dec4"],
                "keys": r["keys"],
                "target": r["target"],
                "locks": r["locks"],
                "di": r["hazards"],
            }
            for rk, r in w4_triples[:15]
        ],
        "w4_2hop_count": len(w4_2hop),
        "w4_resurrections": [
            {
                "rank": r["rank"],
                "best_key_card_id": r["best_key_card_id"],
                "best_key_id": r["best_key_id"],
                "killed_card_id": r["killed_card_id"],
                "lock_id": r["lock_id"],
                "smith_ev_over_cost_q": r["smith_ev_over_cost_q"],
                "smith_ev_over_cost_dec4": r["smith_ev_over_cost_dec4"],
            }
            for r in resurrect["resurrectable_dead_ends"]
            if is_w4_p(r["best_key_card_id"]) or is_w4_p(r["killed_card_id"])
        ],
        "resurrect_counts": {
            "direct": len(resurrect.get("resurrectable_dead_ends", [])),
            "2hop": len(resurrect.get("transitive_2hop_resurrections", [])),
            "permanently_firewall_blocked": len(resurrect.get("permanently_firewall_blocked", [])),
        },
        "top5_probes": [
            {
                "prereg_id": p["prereg_id"],
                "braid_class": p["braid_class"],
                "smith_ev_over_cost_q": p["smith_ev_over_cost_q"],
                "smith_ev_over_cost_dec4": p["smith_ev_over_cost_dec4"],
                "key_operators": p["key_operators"],
                "target_card_id": p["target_card_id"],
                "target_lock": p["target_lock"],
            }
            for p in top5["top_unexplored_probes"]
        ],
        "w4_unresolved_locks": [
            u for u in match_all["unresolved_locks"] if is_w4_p(u["card_id"])
        ],
    }
    (EXPEDITION_ROOT / "scratch/braid89_analysis.json").write_text(
        json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "w4_pairs_count": len(w4_pairs),
        "w4_triples_count": len(w4_triples),
        "w4_2hop_count": len(w4_2hop),
        "resurrect_counts": out["resurrect_counts"],
        "w4_resurrections": len(out["w4_resurrections"]),
        "w4_unresolved_locks": len(out["w4_unresolved_locks"]),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
