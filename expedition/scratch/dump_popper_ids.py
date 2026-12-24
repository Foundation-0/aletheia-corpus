import json

with open("/tmp/popper_src/studies/popper-machine/results/survivors_queue.json", "r", encoding="utf-8") as f:
    data = json.load(f)

wanted = {
    # Universal survivors to prove
    "sym_0004", "sym_0033", "sym_0011", "sym_0025", "sym_0020", "sym_0064",
    "sym_0088", "sym_0039", "sym_0045", "sym_0051",
    "sym_0100", "sym_0115", "sym_0107", "sym_0121", "sym_0145", "sym_0150",
    "sym_0204", "sym_0208",
    "sym_0233", "sym_0239", "sym_0249", "sym_1525",
    "sym_0286", "sym_0292", "sym_0297", "sym_0313", "sym_0317",
    "sym_0348", "sym_0352", "sym_0388",
    "sym_0396", "sym_0441", "sym_0445", "sym_0487", "sym_0499",
    "sym_0619", "sym_0630", "sym_0751", "sym_0761",
    "sym_0810", "sym_0892", "sym_1554", "sym_2053", "sym_2090",
    "sym_0923", "sym_0934", "sym_1062", "external_llm_a_104",
    "sym_1155", "sym_1163", "sym_1168", "sym_1179", "sym_1184",
    "sym_1303", "sym_1331", "sym_1340", "sym_1388", "sym_2634",
    # Refuted survivors
    "sym_2150", "sym_0888", "external_llm_a_033",
    "sym_0819", "sym_0827", "sym_1611",
    "sym_0971", "sym_2369", "sym_0951", "sym_0940",
    "sym_2328", "sym_1053",
    "sym_1130", "sym_1120", "sym_1087",
    "sym_1190",
    "sym_1264", "sym_2565",
    "sym_1374", "sym_2597", "sym_1446", "sym_1379", "sym_1385",
}

by_id = {}
for section in ("pareto_sharp_brackets", "all_survivors", "survivors"):
    items = data.get(section, [])
    if isinstance(items, list):
        for item in items:
            cid = item.get("id") or item.get("conjecture_id")
            if cid in wanted:
                by_id[cid] = item

# Also check popper_report.json for any survivors not in pareto_sharp_brackets
with open("/tmp/popper_src/studies/popper-machine/results/popper_report.json", "r", encoding="utf-8") as f:
    rep = json.load(f)
for k, v in rep.items():
    if isinstance(v, list):
        for item in v:
            if isinstance(item, dict):
                cid = item.get("id") or item.get("conjecture_id")
                if cid in wanted and cid not in by_id:
                    by_id[cid] = item
    elif isinstance(v, dict):
        for k2, v2 in v.items():
            if isinstance(v2, list):
                for item in v2:
                    if isinstance(item, dict):
                        cid = item.get("id") or item.get("conjecture_id")
                        if cid in wanted and cid not in by_id:
                            by_id[cid] = item

for cid in sorted(wanted):
    if cid in by_id:
        it = by_id[cid]
        ps = "P" if it.get("is_pareto_sharp") else " "
        print(f"{cid:18s} | {ps} | {it.get('domain'):21s} | {it.get('lhs_expr')} {it.get('op')} {it.get('rhs_expr')} | checked={it.get('total_checked')}")
    else:
        print(f"{cid} | MISSING")
