#!/usr/bin/env python3
"""Analyze 106-card braid_matcher + C11 native_accel outputs for Corpus Pass #119."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NEW_PREFIXES = tuple(f"portal:P{i}_" for i in range(475, 492))


def is_new(card_id: str) -> bool:
    return any(card_id.startswith(p) for p in NEW_PREFIXES)


def main() -> None:
    match_data = json.loads((ROOT / "scratch/braid_matcher_106_match_all.json").read_text())
    res_data = json.loads((ROOT / "scratch/braid_matcher_106_resurrect.json").read_text())
    top5_data = json.loads((ROOT / "scratch/braid_matcher_106_top5.json").read_text())
    selftest_data = json.loads((ROOT / "scratch/braid_matcher_106_selftest.json").read_text())
    native_data = json.loads((ROOT / "scratch/native_accel_106_cpu_bench.json").read_text())

    mp = match_data["payload"]
    rp = res_data["payload"]

    pairs = mp["pairwise_matches"]
    top_triples = mp["triplewise_matches"]
    top_new_triples = mp["top_new_unexplored_triplewise"]
    firewalls = mp["firewall_rejections"]
    unresolved = mp["unresolved_locks"]
    res_dead_ends = rp["resurrectable_dead_ends"]
    perm_blocked = rp["permanently_firewall_blocked"]
    open_walls = rp["unresolved_open_walls"]

    new_pairs = [
        p for p in pairs
        if is_new(p["key_card_id"]) or is_new(p["target_card_id"])
    ]
    new_pairs_as_key = [p for p in pairs if is_new(p["key_card_id"])]
    new_pairs_as_target = [p for p in pairs if is_new(p["target_card_id"])]
    new_triples_in_top50 = [
        t for t in top_triples
        if any(is_new(k) for k in t["key_cards"]) or is_new(t["target_card_id"])
    ]
    new_firewalls = [
        f for f in firewalls
        if is_new(f["key_card_id"]) or is_new(f["target_card_id"])
    ]
    new_unresolved = [u for u in unresolved if is_new(u["card_id"])]
    new_res_best = [r for r in res_dead_ends if is_new(r.get("best_key_card_id", ""))]

    di_pair_counts = Counter()
    for p in pairs:
        for h in p.get("di_hazards", []):
            key = h.get("hazard_id") or h.get("id") or json.dumps(h, sort_keys=True) if isinstance(h, dict) else str(h)
            di_pair_counts[key] += 1

    per_new_card = {}
    for idx in range(475, 492):
        pref = f"portal:P{idx}_"
        per_new_card[f"P{idx}"] = {
            "pairs_as_key": sum(1 for p in pairs if p["key_card_id"].startswith(pref)),
            "pairs_as_target": sum(1 for p in pairs if p["target_card_id"].startswith(pref)),
            "firewalls_involved": sum(
                1 for f in firewalls
                if f["key_card_id"].startswith(pref) or f["target_card_id"].startswith(pref)
            ),
            "unresolved_locks": sum(
                1 for u in unresolved if u["card_id"].startswith(pref)
            ),
            "resurrectable_best_key_hits": sum(
                1 for r in res_dead_ends if r.get("best_key_card_id", "").startswith(pref)
            ),
        }

    out = {
        "shas": {
            "selftest_json_payload": selftest_data["deterministic_payload_sha256"],
            "match_all_json_payload": match_data["deterministic_payload_sha256"],
            "resurrect_json_payload": res_data["deterministic_payload_sha256"],
            "top5_json_payload": top5_data["deterministic_payload_sha256"],
        },
        "match_summary": mp["summary"],
        "resurrect_summary": rp["summary"],
        "new_cards_p475_p491_contributions": {
            "new_pairs_total": len(new_pairs),
            "new_pairs_as_key": len(new_pairs_as_key),
            "new_pairs_as_target": len(new_pairs_as_target),
            "new_triples_in_top50": len(new_triples_in_top50),
            "new_firewalls_count": len(new_firewalls),
            "new_unresolved_locks_count": len(new_unresolved),
            "new_resurrectable_best_key_count": len(new_res_best),
            "per_card": per_new_card,
        },
        "di_pair_hazards": dict(sorted(di_pair_counts.items())),
        "top_10_pairs": [
            {
                "rank": p["rank"],
                "braid_id": p["braid_id"],
                "smith_q": p["smith_ev_over_cost_q"],
                "smith_dec4": p["smith_ev_over_cost_dec4"],
                "novelty_status": p["novelty_status"],
                "di_hazards": p.get("di_hazards", []),
            }
            for p in pairs[:10]
        ],
        "top_15_new_pairs": [
            {
                "global_rank": p["rank"],
                "braid_id": p["braid_id"],
                "key_evidence_tag": p["key_evidence_tag"],
                "smith_q": p["smith_ev_over_cost_q"],
                "smith_dec4": p["smith_ev_over_cost_dec4"],
                "novelty_status": p["novelty_status"],
                "di_hazards": p.get("di_hazards", []),
            }
            for p in new_pairs[:15]
        ],
        "top_10_triples": [
            {
                "rank": t["rank"],
                "braid_id": t["braid_id"],
                "smith_q": t["smith_ev_over_cost_q"],
                "smith_dec4": t["smith_ev_over_cost_dec4"],
                "novelty_status": t["novelty_status"],
            }
            for t in top_triples[:10]
        ],
        "new_triples_in_top50": [
            {
                "global_rank": t["rank"],
                "braid_id": t["braid_id"],
                "smith_q": t["smith_ev_over_cost_q"],
                "smith_dec4": t["smith_ev_over_cost_dec4"],
                "novelty_status": t["novelty_status"],
            }
            for t in new_triples_in_top50
        ],
        "top_new_unexplored_triplewise_first10": [
            {
                "rank": t["rank"],
                "braid_id": t["braid_id"],
                "smith_q": t["smith_ev_over_cost_q"],
                "smith_dec4": t["smith_ev_over_cost_dec4"],
            }
            for t in top_new_triples[:10]
        ],
        "new_firewalls": firewalls if len(firewalls) <= 30 else new_firewalls,
        "new_unresolved": new_unresolved,
        "new_resurrectable_best_keys": [
            {
                "rank": r["rank"],
                "killed_card_id": r["killed_card_id"],
                "lock_id": r["lock_id"],
                "best_key_card_id": r["best_key_card_id"],
                "best_key_id": r["best_key_id"],
                "smith_q": r["smith_ev_over_cost_q"],
                "smith_dec4": r["smith_ev_over_cost_dec4"],
            }
            for r in new_res_best
        ],
        "permanently_firewall_blocked_summary": [
            {
                "killed_card_id": b["killed_card_id"],
                "lock_id": b["lock_id"],
                "reason_codes": b["reason_codes"],
                "blocked_keys_count": len(b["blocked_keys"]),
            }
            for b in perm_blocked
        ],
        "open_walls_count": len(open_walls),
        "top5_unexplored": [
            {
                "rank": t["rank"],
                "braid_id": t["braid_id"],
                "smith_q": t["smith_ev_over_cost_q"],
                "smith_dec4": t["smith_ev_over_cost_dec4"],
            }
            for t in top5_data["payload"]["top_unexplored_probes"]
        ],
        "native_parity": native_data["braid_hypergraph"]["real_corpus_parity"],
    }

    out_path = ROOT / "scratch/braid_106_analysis.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
