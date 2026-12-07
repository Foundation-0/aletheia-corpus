#!/usr/bin/env python3
"""Idempotent atomic merge of the 17 Dec-05 portal cards (P455..P471) into operator_cards.json."""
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


BUNDLE_SPECS: tuple[tuple[str, dict[str, tuple[str, str]]], ...] = (
    (
        "scratch/CARDS_PORTAL_DEC05_HITCHHIKE.json",
        {
            "portal:P455_soubki_tan_trait_hitchhiking_price": (
                "portal:P455_soubki_tan_trait_hitchhiking_price",
                "Portal 455:",
            ),
            "portal:P456_heinzerling_inui_lrh_spectrum": (
                "portal:P456_heinzerling_inui_lrh_spectrum",
                "Portal 456:",
            ),
            "portal:P457_gurnee_tegmark_space_time_probes": (
                "portal:P457_gurnee_tegmark_space_time_probes",
                "Portal 457:",
            ),
        },
    ),
    (
        "scratch/CARDS_PORTAL_DEC05_BANKVAL_ABC.json",
        {
            "portal:TMP_BV_C_abc_cyclic_slab": (
                "portal:P458_abc_cyclic_slab",
                "Portal 458:",
            ),
            "portal:TMP_BV_D_datology_gcl": (
                "portal:P459_datology_gcl",
                "Portal 459:",
            ),
            "portal:TMP_BV_E_zenodo_sunpoly": (
                "portal:P460_zenodo_sunpoly",
                "Portal 460:",
            ),
            "portal:TMP_BV_F_riddlehe_bank_of_values": (
                "portal:P461_riddlehe_bank_of_values",
                "Portal 461:",
            ),
        },
    ),
    (
        "scratch/CARDS_PORTAL_DEC05_JEPA_SPHERE.json",
        {
            "portal:TMP_JS_G_levjepa_scaling": (
                "portal:P462_levjepa_scaling",
                "Portal 462:",
            ),
            "portal:TMP_JS_H_tufa_sampler_resets": (
                "portal:P463_tufa_sampler_resets",
                "Portal 463:",
            ),
            "portal:TMP_JS_I_sphere_encoder_s3": (
                "portal:P464_sphere_encoder_s3",
                "Portal 464:",
            ),
            "portal:TMP_JS_J_fragile_edits_nullspace": (
                "portal:P465_fragile_edits_nullspace",
                "Portal 465:",
            ),
            "portal:TMP_JS_K_cleanjepa_grid9": (
                "portal:P466_cleanjepa_grid9",
                "Portal 466:",
            ),
        },
    ),
    (
        "scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json",
        {
            "portal:TMP_EQB_L_aimone_structure_trace": (
                "portal:P467_aimone_structure_trace",
                "Portal 467:",
            ),
            "portal:TMP_EQB_M_nadm_mirror_twin": (
                "portal:P468_nadm_mirror_twin",
                "Portal 468:",
            ),
            "portal:TMP_EQB_N_aaronson_postbqp_pp": (
                "portal:P469_aaronson_postbqp_pp",
                "Portal 469:",
            ),
            "portal:TMP_EQB_O_sovit_shape_scaling": (
                "portal:P470_sovit_shape_scaling",
                "Portal 470:",
            ),
            "portal:TMP_EQB_P_soket_eka1_raslnet": (
                "portal:P471_soket_eka1_raslnet",
                "Portal 471:",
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
    # Check for any lingering TMP_ cross-references inside card fields.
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

    all_remaps: dict[str, tuple[str, str]] = {}
    for _, mp in BUNDLE_SPECS:
        all_remaps.update(mp)

    incoming_cards: list[dict[str, Any]] = []
    for rel_path, mp in BUNDLE_SPECS:
        bpath = EXPEDITION_ROOT / rel_path
        braw = bm.strict_read_bytes_nofollow(bpath, rel_path)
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
    bm.require_ok(len(reloaded) == 87, "ERR_POST_COUNT", f"expected 87 cards, got {len(reloaded)}")

    # Compute per-card incremental deltas starting from the 70-card baseline
    incoming_id_set = {c["card_id"] for c in incoming_cards}
    base_70_cards = [c for c in reloaded if c["card_id"] not in incoming_id_set]
    per_card_yield: list[dict[str, Any]] = []
    if len(base_70_cards) == 70:
        cum_cards = list(base_70_cards)
        prev_match = bm.BraidIndex(cum_cards).match_all()["payload"]
        prev_pairs = {m["braid_id"] for m in prev_match["pairwise_matches"]}
        prev_triples_total = prev_match["summary"]["triplewise_matches_total"]
        prev_2hop_total = prev_match["summary"]["transitive_2hop_total"]
        prev_walls = prev_match["summary"]["unresolved_locks_total"]
        for nc in incoming_cards:
            cum_cards.append(nc)
            cur_match = bm.BraidIndex(cum_cards).match_all()["payload"]
            cur_pairs = {m["braid_id"] for m in cur_match["pairwise_matches"]}
            cur_triples_total = cur_match["summary"]["triplewise_matches_total"]
            cur_2hop_total = cur_match["summary"]["transitive_2hop_total"]
            cur_walls = cur_match["summary"]["unresolved_locks_total"]
            new_p = cur_pairs - prev_pairs
            per_card_yield.append({
                "card_id": nc["card_id"],
                "status": nc["status"],
                "delta_pairs": len(new_p),
                "delta_triples_total": cur_triples_total - prev_triples_total,
                "delta_2hop_total": cur_2hop_total - prev_2hop_total,
                "delta_open_walls": cur_walls - prev_walls,
                "new_open_wall_ids": [lk["lock_id"] for lk in nc["locks"] if lk["historical_status"] == "OPEN"],
            })
            prev_pairs = cur_pairs
            prev_triples_total = cur_triples_total
            prev_2hop_total = cur_2hop_total
            prev_walls = cur_walls

    out = {
        "schema": "aletheia.dec05_ledger_merge_17.v1",
        "pre_count": pre_count,
        "post_count": len(reloaded),
        "added_count": len(added_ids),
        "skipped_count": len(skipped_ids),
        "added_ids": added_ids,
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
