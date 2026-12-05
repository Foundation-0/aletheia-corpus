#!/usr/bin/env python3
"""Analyze 87-card braid_matcher + C11 braid_hypergraph results for §31 & receipt."""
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


def main() -> int:
    cards = bm.load_card_store(EXPEDITION_ROOT / bm.DEFAULT_CARDS_REL)
    match_all = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_87_match_all.json").read_text())["payload"]
    resurrect = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_87_resurrect.json").read_text())["payload"]
    top5 = json.loads((EXPEDITION_ROOT / "scratch/braid_matcher_87_top5.json").read_text())["payload"]

    # Also pull full 430 triples directly from native C11 braid_hypergraph!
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

    def is_new_p(cid: str) -> bool:
        return cid.startswith("portal:P455_") or cid.startswith("portal:P456_") or cid.startswith("portal:P457_") or any(
            cid.startswith(f"portal:P{n}_") for n in range(458, 472)
        )

    def tag_group(cid: str) -> str:
        if is_new_p(cid):
            return "DEC05_NEW"
        if any(cid.startswith(f"portal:P{n}_") for n in range(443, 455)):
            return "WAVE12_P443_P454"
        if "halo" in cid or "orthtriad" in cid or "cispo" in cid or "qsi" in cid:
            return "HALO"
        if "sili" in cid or "qwen4" in cid or "b2" in cid or "track2" in cid:
            return "SILI"
        if "aletheia" in cid or "sop12" in cid or "law2b" in cid:
            return "ALETHEIA"
        return "OTHER"

    # Pairwise DI histogram
    pair_haz_hist: dict[str, int] = {}
    pair_di_count = 0
    for r in match_all["pairwise_matches"]:
        if r["di_hazards"]:
            pair_di_count += 1
        for h in r["di_hazards"]:
            hc = h["hazard_code"]
            pair_haz_hist[hc] = pair_haz_hist.get(hc, 0) + 1

    # Triplewise DI histogram (all 430)
    tri_haz_hist: dict[str, int] = {}
    tri_di_count = 0
    for r in c_triples:
        if r["hazards"]:
            tri_di_count += 1
        for hc in r["hazards"]:
            tri_haz_hist[hc] = tri_haz_hist.get(hc, 0) + 1

    # Rej histogram
    rej_hist: dict[str, int] = {}
    for r in match_all["firewall_rejections"]:
        rc_code = r["reason_code"]
        rej_hist[rc_code] = rej_hist.get(rc_code, 0) + 1

    # Cross-wave pairs involving P455..P471
    new_pairs = [
        (idx + 1, r)
        for idx, r in enumerate(match_all["pairwise_matches"])
        if is_new_p(r["key_card_id"]) or is_new_p(r["target_card_id"])
    ]
    intra_new_pairs = [
        (rk, r) for rk, r in new_pairs if is_new_p(r["key_card_id"]) and is_new_p(r["target_card_id"])
    ]
    cross_new_pairs = [
        (rk, r) for rk, r in new_pairs if not (is_new_p(r["key_card_id"]) and is_new_p(r["target_card_id"]))
    ]

    # Cross-wave triples involving P455..P471
    new_triples = [
        (idx + 1, r)
        for idx, r in enumerate(c_triples)
        if is_new_p(r["keys"][0]) or is_new_p(r["keys"][1]) or is_new_p(r["target"])
    ]
    intra_new_triples = [
        (rk, r) for rk, r in new_triples if all(is_new_p(x) for x in (*r["keys"], r["target"]))
    ]
    two_new_triples = [
        (rk, r) for rk, r in new_triples if sum(1 for x in (*r["keys"], r["target"]) if is_new_p(x)) == 2
    ]

    out = {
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
            "tri_di_count_all430": tri_di_count,
            "tri_haz_hist_all430": dict(sorted(tri_haz_hist.items(), key=lambda kv: (-kv[1], kv[0]))),
        },
        "firewall_rejection_hist": dict(sorted(rej_hist.items(), key=lambda kv: (-kv[1], kv[0]))),
        "firewall_rejections_new_wave": [
            r for r in match_all["firewall_rejections"] if is_new_p(r["key_card_id"]) or is_new_p(r["target_card_id"])
        ],
        "top15_overall_pairs": [
            {
                "rank": i + 1,
                "q": r["smith_ev_over_cost_q"],
                "dec4": r["smith_ev_over_cost_dec4"],
                "key_card_id": r["key_card_id"],
                "key_id": r["key_id"],
                "target_card_id": r["target_card_id"],
                "lock_id": r["lock_id"],
                "cross_pillar": r["cross_pillar"],
                "novelty_status": r["novelty_status"],
                "di": [h["hazard_code"] for h in r["di_hazards"]],
            }
            for i, r in enumerate(match_all["pairwise_matches"][:15])
        ],
        "top15_new_wave_pairs": [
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
            for rk, r in new_pairs[:15]
        ],
        "intra_new_pairs": [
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
            for rk, r in intra_new_pairs
        ],
        "top15_overall_triples": [
            {
                "rank": i + 1,
                "q": r["smith_ev_over_cost_q"],
                "dec4": r["smith_ev_over_cost_dec4"],
                "key_cards": r["key_cards"],
                "target_card_id": r["target_card_id"],
                "locks_unlocked": r["locks_unlocked"],
                "cross_pillar": r["cross_pillar"],
                "novelty_status": r["novelty_status"],
                "di": [h["hazard_code"] for h in r["di_hazards"]],
            }
            for i, r in enumerate(match_all["triplewise_matches"][:15])
        ],
        "top15_new_wave_triples_all430": [
            {
                "overall_rank": rk,
                "q": r["ratio_q"],
                "dec4": r["ratio_dec4"],
                "keys": r["keys"],
                "target": r["target"],
                "locks": r["locks"],
                "di": r["hazards"],
            }
            for rk, r in new_triples[:15]
        ],
        "two_new_triples_top10": [
            {
                "overall_rank": rk,
                "q": r["ratio_q"],
                "dec4": r["ratio_dec4"],
                "keys": r["keys"],
                "target": r["target"],
                "locks": r["locks"],
                "di": r["hazards"],
            }
            for rk, r in two_new_triples[:10]
        ],
        "intra_new_triples": [
            {
                "overall_rank": rk,
                "q": r["ratio_q"],
                "dec4": r["ratio_dec4"],
                "keys": r["keys"],
                "target": r["target"],
                "locks": r["locks"],
                "di": r["hazards"],
            }
            for rk, r in intra_new_triples
        ],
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
        "new_resurrections": [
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
            if is_new_p(r["best_key_card_id"]) or is_new_p(r["killed_card_id"])
        ][:20],
        "permanently_firewall_blocked": resurrect["permanently_firewall_blocked"],
        "unresolved_open_walls_new": [
            u for u in match_all["unresolved_locks"] if is_new_p(u["card_id"])
        ],
    }
    (EXPEDITION_ROOT / "scratch/braid87_analysis.json").write_text(
        json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "new_pairs_total": len(new_pairs),
        "intra_new_pairs": len(intra_new_pairs),
        "cross_new_pairs": len(cross_new_pairs),
        "new_triples_total": len(new_triples),
        "two_new_triples": len(two_new_triples),
        "intra_new_triples": len(intra_new_triples),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
