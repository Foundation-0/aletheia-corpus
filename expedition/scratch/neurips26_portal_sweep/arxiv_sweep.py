#!/usr/bin/env python3
"""Post-NeurIPS 2026 arXiv discovery sweep (read-only public API).

Stdlib-only. Queries export.arxiv.org for the four target axes, filters to
2026 submissions, dedupes by bare arXiv ID, and writes a JSON candidate pool
plus a compact TSV for human scanning. No scraping, no bypasses.
"""
import json
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

OUT = Path(__file__).resolve().parent
API = "https://export.arxiv.org/api/query"
NS = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}

AXES = {
    "A1_quant": [
        'all:"FP4" AND all:"quantization"',
        'all:"NVFP4"',
        'all:"MXFP4"',
        'all:"INT4" AND all:"quantization"',
        'all:"Hadamard" AND all:"quantization"',
        'all:"mixed-precision" AND all:"quantization"',
        'all:"outlier" AND all:"quantization" AND all:"LLM"',
        'all:"Hessian" AND all:"quantization"',
    ],
    "A2_interp": [
        'all:"mechanistic interpretability"',
        'all:"sleep" AND all:"consolidation" AND all:"neural"',
        'all:"replay" AND all:"consolidation" AND all:"transformer"',
        'all:"weight editing"',
        'all:"model editing" AND all:"subspace"',
        'all:"subspace projection" AND all:"editing"',
        'all:"knowledge editing" AND all:"LLM"',
    ],
    "A3_looped": [
        'all:"looped transformer"',
        'all:"weight-tied" AND all:"transformer"',
        'all:"recurrent depth"',
        'all:"iterative depth"',
        'all:"deep equilibrium" AND all:"transformer"',
        'all:"test-time" AND all:"depth" AND all:"transformer"',
        'all:"looped" AND all:"quantization"',
    ],
    "A4_infra": [
        'all:"prefill-decode" AND all:"disaggregation"',
        'all:"PD-disaggregated"',
        'all:"paged attention"',
        'all:"KV cache" AND all:"paging"',
        'all:"GRPO"',
        'all:"group relative policy optimization"',
        'all:"advantage shaping"',
        'all:"negative samples" AND all:"reinforcement learning"',
    ],
}


def fetch(query: str, max_results: int = 20) -> list[dict]:
    params = {
        "search_query": query,
        "start": 0,
        "max_results": max_results,
        "sortBy": "submittedDate",
        "sortOrder": "descending",
    }
    url = API + "?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"User-Agent": "moissanite-portal-sweep/1.0 (public read-only research)"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        body = resp.read()
    root = ET.fromstring(body)
    entries = []
    for e in root.findall("a:entry", NS):
        raw_id = (e.findtext("a:id", default="", namespaces=NS) or "").strip()
        base = raw_id.rsplit("/abs/", 1)[-1].split("v")[0]
        pub = (e.findtext("a:published", default="", namespaces=NS) or "").strip()
        entries.append({
            "id": base,
            "title": " ".join((e.findtext("a:title", default="", namespaces=NS) or "").split()),
            "published": pub,
            "updated": (e.findtext("a:updated", default="", namespaces=NS) or "").strip(),
            "authors": [a.findtext("a:name", default="", namespaces=NS) for a in e.findall("a:author", NS)],
            "categories": [c.get("term") for c in e.findall("a:category", NS)],
            "comment": " ".join((e.findtext("arxiv:comment", default="", namespaces=NS) or "").split()),
            "journal_ref": " ".join((e.findtext("arxiv:journal_ref", default="", namespaces=NS) or "").split()),
            "summary": " ".join((e.findtext("a:summary", default="", namespaces=NS) or "").split()),
        })
    return entries


def main() -> None:
    pool: dict[str, dict] = {}
    hits_by_query: dict[str, list[str]] = {}
    for axis, queries in AXES.items():
        for q in queries:
            try:
                got = fetch(q)
            except Exception as exc:  # network hiccup: record and continue
                hits_by_query[q] = [f"ERROR: {exc}"]
                time.sleep(3)
                continue
            ids = []
            for ent in got:
                if not ent["published"].startswith("2026"):
                    continue
                ids.append(ent["id"])
                if ent["id"] not in pool:
                    ent["axis"] = axis
                    ent["query"] = q
                    pool[ent["id"]] = ent
            hits_by_query[q] = ids
            print(f"[{axis}] {q} -> {len(ids)} fresh 2026 hits", flush=True)
            time.sleep(3)
    ordered = sorted(pool.values(), key=lambda d: d["published"], reverse=True)
    (OUT / "arxiv_pool.json").write_text(json.dumps(ordered, indent=1))
    (OUT / "arxiv_queries.json").write_text(json.dumps(hits_by_query, indent=1))
    with (OUT / "arxiv_pool.tsv").open("w") as fh:
        fh.write("id\tpublished\taxis\ttitle\n")
        for d in ordered:
            fh.write(f"{d['id']}\t{d['published'][:10]}\t{d['axis']}\t{d['title']}\n")
    print(f"TOTAL UNIQUE 2026 POOL: {len(ordered)}")


if __name__ == "__main__":
    main()
