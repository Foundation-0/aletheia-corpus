#!/usr/bin/env python3
"""Idempotent atomic merge of the 17 Dec-05 R3 blinded-certified cards (P475..P491) into operator_cards.json."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = EXPEDITION_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import braid_matcher as bm  # noqa: E402


EXPECTED_INPUT_SHAS: dict[str, str] = {
    "scratch/CARDS_PORTAL_PLATOS_KEY.json": "fd05a6c3b5941343ad7fc1225e19e57b622779a3b304a84b234bcc481b12a916",
    "scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json": "1529475c94588fc4092cb2007a7ed1f55c5d1889273ab3dd66ffe44d1ed5a8b5",
    "scratch/CARDS_REALITY_WAVEB_CANDIDATES.json": "4269e9f6c466298fe0c141928a2b899d666e50a03d970346ebe3903dfb277837",
}

BUNDLE_SPECS: tuple[tuple[str, dict[str, tuple[str, str]]], ...] = (
    (
        "scratch/CARDS_PORTAL_PLATOS_KEY.json",
        {
            "portal:TMP_PK_1_platos_key_procrustes_hebbian": (
                "portal:P475_platos_key_procrustes_hebbian",
                "Portal 475:",
            ),
            "portal:TMP_PK_2_ladybug_icebug_latentpedia_csr": (
                "portal:P476_ladybug_icebug_latentpedia_csr",
                "Portal 476:",
            ),
            "portal:TMP_PK_3_hbri_hankel_relational_generator": (
                "portal:P477_hbri_hankel_relational_generator",
                "Portal 477:",
            ),
            "portal:TMP_PK_4_vasileva_verifier_decay_rsi": (
                "portal:P478_vasileva_verifier_decay_rsi",
                "Portal 478:",
            ),
        },
    ),
    (
        "scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json",
        {
            "portal:TMP_RP1_kinetic_proofreading_tur": (
                "portal:P479_r1_kinetic_proofreading_tur",
                "Portal 479 (Reality RP-1):",
            ),
            "portal:TMP_RP2_e8_h4_girih_quasicrystal": (
                "portal:P480_r2_e8_h4_girih_quasicrystal",
                "Portal 480 (Reality RP-2):",
            ),
            "portal:TMP_RP3_crn_deficiency_zero_toric": (
                "portal:P481_r3_crn_deficiency_zero_toric",
                "Portal 481 (Reality RP-3):",
            ),
            "portal:TMP_RP4_maxwell_kane_lubensky_allostery": (
                "portal:P482_r4_maxwell_kane_lubensky_allostery",
                "Portal 482 (Reality RP-4):",
            ),
            "portal:TMP_RP5_happy_holographic_qecc": (
                "portal:P483_r5_happy_holographic_qecc",
                "Portal 483 (Reality RP-5):",
            ),
            "portal:TMP_RP6_nonreciprocal_exceptional_points": (
                "portal:P484_r6_nonreciprocal_exceptional_points",
                "Portal 484 (Reality RP-6):",
            ),
            "portal:TMP_RP7_entorhinal_grid_rrns_code": (
                "portal:P485_r7_entorhinal_grid_rrns_code",
                "Portal 485 (Reality RP-7):",
            ),
        },
    ),
    (
        "scratch/CARDS_REALITY_WAVEB_CANDIDATES.json",
        {
            "portal:TMP_WB_R8_morphogenesis_dec_attractor": (
                "portal:P486_r8_morphogenesis_dec_attractor",
                "Portal 486 (Wave-B R8):",
            ),
            "portal:TMP_WB_R9_unitary_wave_topological_phononics": (
                "portal:P487_r9_unitary_wave_topological_phononics",
                "Portal 487 (Wave-B R9):",
            ),
            "portal:TMP_WB_R10_germinal_center_affinity_breadth": (
                "portal:P488_r10_germinal_center_affinity_breadth",
                "Portal 488 (Wave-B R10):",
            ),
            "portal:TMP_WB_R11_onsager_commutator_cascade_gate": (
                "portal:P489_r11_onsager_commutator_cascade_gate",
                "Portal 489 (Wave-B R11):",
            ),
            "portal:TMP_WB_R12_burgers_cocycle_holonomy_bifurcation": (
                "portal:P490_r12_burgers_cocycle_holonomy_bifurcation",
                "Portal 490 (Wave-B R12):",
            ),
            "portal:TMP_WB_R13_physarum_murray_katifori_alkashi": (
                "portal:P491_r13_physarum_murray_katifori_alkashi",
                "Portal 491 (Wave-B R13):",
            ),
        },
    ),
)


def _remap_title(title: str, target_prefix: str) -> str:
    idx = title.find(":")
    bm.require_ok(idx > 0, "ERR_TITLE_COLON", f"unexpected card title format: {title!r}")
    return target_prefix + title[idx + 1 :]


def _remap_card(raw_card: dict[str, Any], mapping: dict[str, tuple[str, str]]) -> dict[str, Any]:
    old_id = raw_card.get("card_id")
    bm.require_ok(type(old_id) is str and old_id in mapping, "ERR_UNEXPECTED_CARD_ID", f"missing map for {old_id!r}")
    new_id, title_prefix = mapping[old_id]
    cloned = json.loads(bm.canonical_json_bytes(raw_card).decode("utf-8"))
    cloned["card_id"] = new_id
    cloned["title"] = _remap_title(cloned["title"], title_prefix)
    serialized = bm.canonical_json_bytes(cloned).decode("utf-8")
    bm.require_ok("TMP_" not in serialized, "ERR_LINGERING_TMP_REF", f"lingering TMP_ in {new_id}")
    return bm.validate_operator_card_v2(cloned, ctx=new_id)


def main() -> int:
    store_path = EXPEDITION_ROOT / bm.DEFAULT_CARDS_REL
    raw_store = bm.strict_read_bytes_nofollow(store_path, "operator_cards.json")
    store_obj = bm.parse_strict_json_bytes(raw_store, "operator_cards.json")
    bm.require_ok(store_obj.get("schema") == bm.SCHEMA_STORE, "ERR_BAD_STORE_SCHEMA", "invalid store schema")
    existing_cards = bm.load_card_store(store_path)
    existing_by_id = {c["card_id"]: c for c in existing_cards}
    pre_count = len(existing_cards)
    pre_file_sha = hashlib.sha256(raw_store).hexdigest()
    pre_payload_sha = store_obj["deterministic_payload_sha256"]

    incoming_cards: list[dict[str, Any]] = []
    for rel_path, mp in BUNDLE_SPECS:
        bpath = EXPEDITION_ROOT / rel_path
        braw = bm.strict_read_bytes_nofollow(bpath, rel_path)
        actual_sha = hashlib.sha256(braw).hexdigest()
        bm.require_ok(
            actual_sha == EXPECTED_INPUT_SHAS[rel_path],
            "ERR_INPUT_SHA_MISMATCH",
            f"{rel_path} sha {actual_sha} != {EXPECTED_INPUT_SHAS[rel_path]}",
        )
        bobj = bm.parse_strict_json_bytes(braw, rel_path)
        raw_cards = bobj.get("cards")
        bm.require_ok(type(raw_cards) is list and len(raw_cards) == len(mp), "ERR_BUNDLE_LEN", f"{rel_path} length mismatch")
        for rc in raw_cards:
            incoming_cards.append(_remap_card(rc, mp))

    bm.require_ok(len(incoming_cards) == 17, "ERR_TOTAL_NEW", f"expected 17 incoming cards, got {len(incoming_cards)}")

    added_ids: list[str] = []
    skipped_ids: list[str] = []
    merged_by_id = dict(existing_by_id)
    for nc in incoming_cards:
        cid = nc["card_id"]
        if cid in merged_by_id:
            bm.require_ok(
                bm.canonical_json_bytes(merged_by_id[cid]) == bm.canonical_json_bytes(nc),
                "ERR_IDEMPOTENT_CONFLICT",
                f"existing card {cid} differs from incoming card",
            )
            skipped_ids.append(cid)
        else:
            merged_by_id[cid] = nc
            added_ids.append(cid)

    merged_list = [merged_by_id[k] for k in sorted(merged_by_id.keys())]
    bm.require_ok(len(merged_list) == 106, "ERR_POST_COUNT", f"expected 106 cards, got {len(merged_list)}")
    titles = [c["title"] for c in merged_list]
    bm.require_ok(len(set(titles)) == len(titles), "ERR_DUP_TITLE", "duplicate card titles detected")

    stats = dict(store_obj["payload"].get("source_corpus_stats", {}))
    stats["ingested_cli_cards"] = int(stats.get("ingested_cli_cards", 0)) + len(added_ids)

    if added_ids:
        saved = bm.save_card_store(store_path, merged_list, stats)
        post_bytes = bm.strict_read_bytes_nofollow(store_path, "operator_cards.json")
        post_file_sha = hashlib.sha256(post_bytes).hexdigest()
        post_payload_sha = saved["deterministic_payload_sha256"]
    else:
        post_file_sha = pre_file_sha
        post_payload_sha = pre_payload_sha

    reloaded = bm.load_card_store(store_path)
    bm.require_ok(len(reloaded) == 106, "ERR_RELOAD_COUNT", f"expected 106 reloaded cards, got {len(reloaded)}")

    incoming_id_set = {c["card_id"] for c in incoming_cards}
    base_89_cards = [c for c in reloaded if c["card_id"] not in incoming_id_set]
    per_card_yield: list[dict[str, Any]] = []
    if len(base_89_cards) == 89:
        cum_cards = list(base_89_cards)
        prev_match = bm.BraidIndex(cum_cards).match_all()["payload"]
        prev_pairs = {m["braid_id"] for m in prev_match["pairwise_matches"]}
        prev_triples_total = prev_match["summary"]["triplewise_matches_total"]
        prev_2hop_total = prev_match["summary"]["transitive_2hop_total"]
        prev_3hop_total = prev_match["summary"]["transitive_3hop_total"]
        prev_walls = prev_match["summary"]["unresolved_locks_total"]
        for nc in incoming_cards:
            cum_cards.append(nc)
            cur_match = bm.BraidIndex(cum_cards).match_all()["payload"]
            cur_pairs = {m["braid_id"] for m in cur_match["pairwise_matches"]}
            cur_triples_total = cur_match["summary"]["triplewise_matches_total"]
            cur_2hop_total = cur_match["summary"]["transitive_2hop_total"]
            cur_3hop_total = cur_match["summary"]["transitive_3hop_total"]
            cur_walls = cur_match["summary"]["unresolved_locks_total"]
            new_p = cur_pairs - prev_pairs
            per_card_yield.append({
                "card_id": nc["card_id"],
                "status": nc["status"],
                "evidence_tag": nc["evidence_tag"],
                "delta_pairs": len(new_p),
                "delta_triples_total": cur_triples_total - prev_triples_total,
                "delta_2hop_total": cur_2hop_total - prev_2hop_total,
                "delta_3hop_total": cur_3hop_total - prev_3hop_total,
                "delta_open_walls": cur_walls - prev_walls,
                "new_open_wall_ids": [lk["lock_id"] for lk in nc["locks"] if lk["historical_status"] == "OPEN"],
            })
            prev_pairs = cur_pairs
            prev_triples_total = cur_triples_total
            prev_2hop_total = cur_2hop_total
            prev_3hop_total = cur_3hop_total
            prev_walls = cur_walls

    out = {
        "schema": "aletheia.dec05_pass119_merge_17cards.v1",
        "pre_count": pre_count,
        "post_count": len(reloaded),
        "added_count": len(added_ids),
        "skipped_count": len(skipped_ids),
        "added_ids": added_ids,
        "skipped_ids": skipped_ids,
        "pre_file_sha256": pre_file_sha,
        "pre_payload_sha256": pre_payload_sha,
        "post_file_sha256": post_file_sha,
        "post_payload_sha256": post_payload_sha,
        "ingested_cli_cards": stats["ingested_cli_cards"],
        "per_card_incremental_yield": per_card_yield,
    }
    sys.stdout.write(bm.canonical_pretty_json(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
