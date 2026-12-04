#!/usr/bin/env python3
"""Read-only inspection of epistemic_rag.sqlite for exact operator hits & cross-links."""
from __future__ import annotations

import json
import sqlite3
from pathlib import Path

DB = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite")
TARGETS = [
    "track:track-s50-zero-dw-state-transport-tomography",
    "repo:Foundation-0/cave-expedition",
    "repo:Foundation-0/quantum",
    "track:track-s108-tokenizer-looping-bridge",
    "track:track-s138-heritage-fractals-interposition",
    "track:track-s147-continuum-universal-invariants",
    "track:track-s149-cave-expedition-historical-theorems",
    "track:track-s109-minimal-medium-terracore",
]

con = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
try:
    node_cols = [r[1] for r in con.execute("PRAGMA table_info(nodes)").fetchall()]
    edge_cols = [r[1] for r in con.execute("PRAGMA table_info(edges)").fetchall()]
    tables = [r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
    out = {"tables": tables, "node_cols": node_cols, "edge_cols": edge_cols, "target_nodes": [], "keyword_hits": {}}
    for nid in TARGETS:
        row = con.execute("SELECT id, node_type, title, summary FROM nodes WHERE id = ?", (nid,)).fetchone()
        if row:
            out["target_nodes"].append({
                "id": row[0],
                "node_type": row[1],
                "title": row[2],
                "summary": (row[3] or "")[:500],
            })
    for kw in ("halo", "circle", "packing", "grok", "autoencoder", "langevin", "kolmogorov", "holoemit", "point-charges", "incentre"):
        rows = con.execute(
            "SELECT id, node_type, title, substr(summary, 1, 220) FROM nodes "
            "WHERE lower(id) LIKE ? OR lower(title) LIKE ? OR lower(summary) LIKE ? LIMIT 6",
            (f"%{kw}%", f"%{kw}%", f"%{kw}%"),
        ).fetchall()
        out["keyword_hits"][kw] = [
            {"id": r[0], "node_type": r[1], "title": r[2], "summary": r[3]} for r in rows
        ]
finally:
    con.close()

Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_papers_raw/rag_inspect.json").write_text(
    json.dumps(out, indent=2), encoding="utf-8"
)
print("WROTE rag_inspect.json")
