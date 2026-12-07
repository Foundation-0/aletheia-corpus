#!/usr/bin/env python3
"""Read-only check of exact_operator edges for EXT_INTERPOSE_PAPERS.json hits."""
from __future__ import annotations

import json
import sqlite3
from pathlib import Path

DB = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite")
INTERPOSE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_PAPERS.json")

data = json.loads(INTERPOSE.read_text(encoding="utf-8"))
rag_ids = [h["node_id"] for h in data.get("rag_hits", [])]

con = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
try:
    out = {}
    for nid in rag_ids:
        rows = con.execute(
            "SELECT e.edge_type, n.id, n.node_type, n.title "
            "FROM edges e JOIN nodes n ON (n.id = e.dst OR n.id = e.src) "
            "WHERE (e.src = ? OR e.dst = ?) AND n.id != ? AND n.node_type = 'exact_operator'",
            (nid, nid, nid),
        ).fetchall()
        out[nid] = [{"edge_type": r[0], "op_id": r[1], "title": r[3]} for r in rows]
finally:
    con.close()

print(json.dumps(out, indent=2))
