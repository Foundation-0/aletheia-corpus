#!/usr/bin/env python3
"""Build the deterministic LPI-480 all-pairs collision matrix from sealed artifacts."""
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sqlite3
from typing import Any

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
OUT = ROOT / "scratch/sprint_dec24/retro_catchall_lpi480"
SWEEP = OUT / "sweep"
DB = ROOT / "cartography/epistemic_rag.sqlite"


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


pi = load_module("portal_interpose", ROOT / "tools/portal_ingest_interpose.py")
ewi = load_module("epistemic_web_indexer", ROOT / "tools/epistemic_web_indexer.py")
erg = load_module("epistemic_rag_graph", ROOT / "tools/epistemic_rag_graph.py")
OPERATOR_SYMBOLS = {row[0]: row[1] for row in erg.OPERATOR_CATALOG}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pillar(text: str) -> str:
    ranked = pi.strip_and_score_pillars(text)[0]
    return str(ranked["pillar"]) if ranked["hit"] else "unclassified"


def qstr(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def expand_braces(value: str) -> list[str]:
    match = re.search(r"\{([^{}]+)\}", value)
    if match is None:
        return [value]
    expanded: list[str] = []
    for choice in match.group(1).split(","):
        replaced = value[:match.start()] + choice + value[match.end():]
        expanded.extend(expand_braces(replaced))
    return expanded


def pointer_score(path: Path, relative: str) -> int:
    upper = path.name.upper()
    score = 100 if path.is_file() else 0
    if any(token in upper for token in ("T0", "RAW", "BRIEF", "DOSSIER")):
        score += 60
    if "RECEIPT" in upper:
        score += 25
    if "FINDINGS" in upper:
        score += 20
    if "AUDIT" in upper or "VERDICT" in upper:
        score += 15
    if any(part.lower() in ("raw_t0", "t0_raw", "t0_sources") for part in path.parts):
        score += 50
    score += {".lean": 12, ".md": 10, ".json": 5, ".txt": 3}.get(path.suffix.lower(), 0)
    if relative.endswith("/"):
        score -= 20
    return score


def ledger_lines() -> dict[int, int]:
    result: dict[int, int] = {}
    path = ROOT / "cartography/PI_IDEAS_LEDGER.md"
    for line_no, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        match = re.match(r"^(?:#{2,6}\s+LPI-(\d+)|- \*\*`?LPI-(\d+))", line)
        if match is not None:
            number = int(match.group(1) or match.group(2))
            result.setdefault(number, line_no)
    return result


LEDGER_LINES = ledger_lines()
POINTER_CACHE: dict[int, dict[str, Any]] = {}


def source_pointer(lpi: int, text: str) -> dict[str, Any]:
    if lpi in POINTER_CACHE:
        return POINTER_CACHE[lpi]
    candidates: list[str] = []
    candidates.extend(target for _label, target in re.findall(r"\[([^\]]{1,160})\]\(([^)]+)\)", text) if "scratch/sprint_dec24/" in target)
    candidates.extend(re.findall(r"(?<![\w/])((?:\.\./)?scratch/sprint_dec24/[^\s`\]\)\"']+)", text))
    expanded: list[str] = []
    for candidate in candidates:
        cleaned = candidate.rstrip(".,;:")
        for item in expand_braces(cleaned):
            while item.startswith("../"):
                item = item[3:]
            expanded.append(item)
    possibilities: list[tuple[int, int, str, Path]] = []
    visited_dirs: set[Path] = set()
    for relative in sorted(set(expanded)):
        path = ROOT / relative
        if not path.exists():
            continue
        if path.is_file():
            possibilities.append((pointer_score(path, relative), -len(relative), relative, path))
            continue
        if path in visited_dirs:
            continue
        visited_dirs.add(path)
        possibilities.append((pointer_score(path, relative), -len(relative), relative, path))
        walked = 0
        for base, dirs, files in os.walk(path):
            dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in {"build", "node_modules"})
            for filename in sorted(files):
                child = Path(base) / filename
                child_relative = child.relative_to(ROOT).as_posix()
                possibilities.append((pointer_score(child, child_relative), -len(child_relative), child_relative, child))
                walked += 1
                if walked >= 3000:
                    break
            if walked >= 3000:
                break
    urls = [u.rstrip(".,);") for u in re.findall(r"https?://[^\s\])`]+", text)]
    if possibilities:
        _score, _neg_len, relative, path = max(possibilities, key=lambda row: (row[0], row[1], row[2]))
        upper = path.name.upper()
        if any(token in upper for token in ("T0", "RAW", "BRIEF", "DOSSIER")):
            kind = "raw_t0_brief_or_extract"
        elif "RECEIPT" in upper:
            kind = "research_receipt"
        else:
            kind = "research_file"
        result = {"pointer": relative, "kind": kind, "external_t0_urls": urls}
    elif urls:
        result = {"pointer": urls[0], "kind": "external_t0_url", "external_t0_urls": urls}
    else:
        line = LEDGER_LINES.get(lpi)
        pointer = f"cartography/PI_IDEAS_LEDGER.md:{line}" if line else "cartography/PI_IDEAS_LEDGER.md"
        result = {"pointer": pointer, "kind": "ledger_line", "external_t0_urls": urls}
    POINTER_CACHE[lpi] = result
    return result


def clean_md(value: str, limit: int = 110) -> str:
    cleaned = re.sub(r"\s+", " ", value).replace("|", "\\|").strip()
    return cleaned[:limit]


def main() -> int:
    manifest_path = OUT / "BLIND_SPOT_MANIFEST.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    status = json.loads((SWEEP / "TOOL_RUN_STATUS.json").read_text(encoding="utf-8"))
    status["caelis_python"] = "~/.venvs/aletheia-gpu/bin/python"
    if status.get("completed") != 45 or status.get("total") != 45:
        raise RuntimeError(f"required tool sweep incomplete: {status.get('completed')}/{status.get('total')}")
    index_doc = json.loads((ROOT / "cartography/EPISTEMIC_WEB_INDEX.json").read_text(encoding="utf-8"))
    con = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
    try:
        graph_sha = dict(con.execute("SELECT key, value FROM meta"))["graph_sha256"]
        rows = con.execute(
            "SELECT id, node_type, org, title, summary, url, operator_tags_json, obstruction_tags_json "
            "FROM nodes WHERE node_type NOT IN ('exact_operator', 'obstruction')"
        ).fetchall()
    finally:
        con.close()
    nodes: list[dict[str, Any]] = []
    for row in rows:
        nodes.append({
            "id": str(row[0]), "node_type": str(row[1]), "org": str(row[2]),
            "title": str(row[3]), "summary": str(row[4]), "url": str(row[5]),
            "ops": frozenset(json.loads(row[6])), "obs": frozenset(json.loads(row[7])),
            "pillar": pillar(f"{row[3]}\n{row[4]}"),
        })
    by_id = {node["id"]: node for node in nodes}
    source_ids = {f"lpi:LPI-{lpi}" for lpi in manifest["missing_from_rag"]}
    sources = sorted((node for node in nodes if node["id"] in source_ids), key=lambda node: node["id"])
    targets = sorted(
        (node for node in nodes if not node["id"].startswith("lpi:") and not node["id"].startswith("portal:recent:")),
        key=lambda node: node["id"],
    )
    target_ids = {node["id"] for node in targets}
    if len(sources) != 45:
        raise RuntimeError(f"expected 45 source nodes, found {len(sources)}")

    pairs: list[dict[str, Any]] = []
    for source in sources:
        lpi = int(re.search(r"LPI-(\d+)", source["id"]).group(1))
        for target in targets:
            shared_ops = source["ops"] & target["ops"]
            if not shared_ops or source["pillar"] == target["pillar"]:
                continue
            if "unclassified" in (source["pillar"], target["pillar"]):
                continue
            shared_obs = source["obs"] & target["obs"]
            score = ewi.compute_exact_bridge_score(source["ops"], source["obs"], target["ops"], target["obs"])
            pairs.append({
                "source_id": source["id"],
                "source_lpi": lpi,
                "source_pillar": source["pillar"],
                "target_id": target["id"],
                "target_type": target["node_type"],
                "target_pillar": target["pillar"],
                "shared_operator_tags": sorted(shared_ops),
                "shared_bare_operators": [OPERATOR_SYMBOLS.get(tag, tag) for tag in sorted(shared_ops)],
                "shared_obstruction_tags": sorted(shared_obs),
                "score_q": qstr(score),
                "_score": score,
            })
    pairs.sort(key=lambda row: (-len(row["shared_operator_tags"]), -row["_score"], row["source_id"], row["target_id"]))
    for row in pairs:
        del row["_score"]

    caelis_by_pair: dict[tuple[str, str], dict[str, Any]] = {}
    triangles: list[dict[str, Any]] = []
    source_receipts: list[dict[str, Any]] = []
    for source in sources:
        lpi = int(re.search(r"LPI-(\d+)", source["id"]).group(1))
        label = f"LPI-{lpi}"
        portal_path = SWEEP / f"{label}.portal.json"
        caelis_path = SWEEP / f"{label}.caelis.json"
        portal = json.loads(portal_path.read_text(encoding="utf-8"))
        caelis = json.loads(caelis_path.read_text(encoding="utf-8"))
        pointer = source_pointer(lpi, f"{source['title']}\n{source['summary']}")
        portal_cross = []
        for hit in portal.get("rag_hits", []):
            target = by_id.get(str(hit.get("node_id", "")))
            if target is None or target["id"] not in target_ids:
                continue
            if target["pillar"] != source["pillar"] and "unclassified" not in (source["pillar"], target["pillar"]):
                portal_cross.append(target["id"])
        source_triangles = []
        for match in caelis.get("rag_matches", []):
            target = by_id.get(str(match.get("card_id", "")))
            if target is None or target["id"] not in target_ids:
                continue
            if target["pillar"] == source["pillar"] or "unclassified" in (source["pillar"], target["pillar"]):
                continue
            shared = sorted(source["ops"] & target["ops"])
            triangle = {
                "source_id": source["id"],
                "source_lpi": lpi,
                "source_pillar": source["pillar"],
                "target_id": target["id"],
                "target_type": target["node_type"],
                "target_title": target["title"],
                "target_pillar": target["pillar"],
                "query_facets": ["lock", "mechanism", "invariant"],
                "caelis_score": match.get("caelis_score"),
                "mean_cayley_det": match.get("mean_cayley_det"),
                "euclidean_cosine": match.get("euclidean_cosine"),
                "shared_operator_tags": shared,
                "shared_bare_operators": [OPERATOR_SYMBOLS.get(tag, tag) for tag in shared],
                "raw_t0_reentry": pointer,
            }
            triangles.append(triangle)
            source_triangles.append(triangle)
            caelis_by_pair[(source["id"], target["id"])] = triangle
        source_receipts.append({
            "lpi": lpi,
            "source_id": source["id"],
            "source_title": source["title"],
            "source_pillar": source["pillar"],
            "portal_json": str(portal_path.relative_to(OUT)),
            "portal_sha256": sha256(portal_path),
            "portal_rag_hit_count": len(portal.get("rag_hits", [])),
            "portal_cross_pillar_prior_hits": sorted(set(portal_cross)),
            "caelis_json": str(caelis_path.relative_to(OUT)),
            "caelis_sha256": sha256(caelis_path),
            "caelis_match_count": len(caelis.get("rag_matches", [])),
            "cross_pillar_cayley_triangle_count": len(source_triangles),
            "raw_t0_reentry": pointer,
        })
    triangles.sort(key=lambda row: (-float(row["caelis_score"]), row["source_id"], row["target_id"]))

    top25: list[dict[str, Any]] = []
    for rank, pair in enumerate(pairs[:25], 1):
        source = by_id[pair["source_id"]]
        target = by_id[pair["target_id"]]
        enriched = {k: v for k, v in pair.items() if k not in ("source_lpi",)}
        enriched.update({
            "rank": rank,
            "source_title": source["title"],
            "target_title": target["title"],
            "target_url": target["url"],
            "raw_t0_reentry": source_pointer(int(pair["source_lpi"]), f"{source['title']}\n{source['summary']}"),
            "caelis": caelis_by_pair.get((pair["source_id"], pair["target_id"])),
        })
        top25.append(enriched)

    payload = {
        "schema": "aletheia.lpi480.layer1_collision_matrix.v1",
        "source_index_sha256": index_doc["index_sha256"],
        "source_rag_graph_sha256": graph_sha,
        "blind_spot_manifest_sha256": sha256(manifest_path),
        "method": {
            "source_lpis": "BLIND_SPOT_MANIFEST.json missing_from_rag (45)",
            "target_policy": "prior nodes only; exclude all lpi:* and portal:recent:* plus taxonomy hubs",
            "pillar_classifier": "tools/portal_ingest_interpose.py strip_and_score_pillars top deterministic hit",
            "pair_policy": "nonempty exact canonical operator intersection and different classified pillars",
            "ranking": "shared operator count desc, exact Fraction score desc, source_id asc, target_id asc",
            "caelis": "tools/caelis_interpose.py geometric_exact; lock/mechanism/invariant query facets",
        },
        "source_count": len(sources),
        "target_count": len(targets),
        "evaluated_pair_count": len(sources) * len(targets),
        "cross_pillar_exact_operator_pair_count": len(pairs),
        "sources_with_exact_operator_collision": len({row["source_id"] for row in pairs}),
        "required_tool_runs": status,
        "source_receipts": source_receipts,
        "top_25": top25,
        "cayley_triangle_count": len(triangles),
        "cayley_triangles": triangles,
        "all_pairs": pairs,
    }
    json_path = OUT / "LAYER1_COLLISION_MATRIX.json"
    json_path.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")

    lines = [
        "# Layer 1 — Deterministic Cross-Portal Collision Matrix (`LPI-480`)",
        "",
        f"- Source index: `{index_doc['index_sha256']}`",
        f"- RAG graph: `{graph_sha}`",
        f"- Evaluated all pairs: `{len(sources) * len(targets)}` (`45` blind-spot sources × `{len(targets)}` prior targets)",
        f"- Cross-pillar exact-operator pairs: `{len(pairs)}` across `{len({row['source_id'] for row in pairs})}/45` sources",
        f"- Cross-pillar Caelis triangle matches: `{len(triangles)}`; required CLI runs: `45/45` portal + `45/45` Caelis",
        "- Ranking: shared-operator count DESC, exact Fraction score DESC, source LPI ASC, target ID ASC.",
        "",
        "## Ranked Top 25 Cross-Domain Exact-Operator Collisions",
        "",
        "| # | Source LPI | Prior target | Pillars (source → target) | Exact bare operators | Q | Caelis | Raw T0 / re-entry pointer |",
        "|---:|---|---|---|---|---:|---:|---|",
    ]
    for row in top25:
        ops = ", ".join(f"`{tag}` ({symbol})" for tag, symbol in zip(row["shared_operator_tags"], row["shared_bare_operators"]))
        caelis_score = row["caelis"]["caelis_score"] if row.get("caelis") else "—"
        pointer = row["raw_t0_reentry"]
        lines.append(
            f"| {row['rank']} | `{row['source_id']}` | `{row['target_id']}` — {clean_md(row['target_title'], 80)} "
            f"| `{row['source_pillar']}` → `{row['target_pillar']}` | {ops} | `{row['score_q']}` | {caelis_score} "
            f"| `{pointer['pointer']}` ({pointer['kind']}) |"
        )
    lines.extend([
        "",
        "## Top 10 Cross-Pillar 3-Body Cayley Triangle Matches",
        "",
        "Each query uses Caelis `lock` / `mechanism` / `invariant` facets; scores are geometric-exact tool outputs, not proof certificates.",
        "",
        "| Source | Prior target | Pillars | Caelis | Mean Cayley det | Shared exact operators |",
        "|---|---|---|---:|---:|---|",
    ])
    for row in triangles[:10]:
        ops = ", ".join(f"`{tag}`" for tag in row["shared_operator_tags"]) or "none (geometric candidate only)"
        lines.append(
            f"| `{row['source_id']}` | `{row['target_id']}` | `{row['source_pillar']}` → `{row['target_pillar']}` "
            f"| {row['caelis_score']} | {row['mean_cayley_det']} | {ops} |"
        )
    lines.extend([
        "",
        "Full pair rows, per-LPI tool SHA-256 receipts, target titles, and all Cayley matches are in `LAYER1_COLLISION_MATRIX.json`. Raw CLI outputs are under `sweep/`.",
        "",
    ])
    (OUT / "LAYER1_COLLISION_MATRIX.md").write_text("\n".join(lines), encoding="utf-8")
    print(json.dumps({
        "json": str(json_path),
        "json_bytes": json_path.stat().st_size,
        "pairs": len(pairs),
        "triangles": len(triangles),
        "top25": len(top25),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
