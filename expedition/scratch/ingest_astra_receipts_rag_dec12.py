#!/usr/bin/env python3
"""Cycle 36 Batch Ingest: Index all public FINDINGS_ASTRA_*.md receipts into epistemic_rag.sqlite.

Pure Python 3 stdlib, flock-safe, idempotent, zero bare asserts, strict privacy guard
(excludes private WC/HALO/client receipts so WC_PRIV=0 and HOME=0), and canonicalizes
the 32 SOP-26 transferred theoretical-physics repos from aska-physical -> Foundation-0.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import sys
import time
from typing import Any

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = EXPEDITION_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import epistemic_rag_graph as erg  # noqa: E402

DEFAULT_DB = EXPEDITION_ROOT / "cartography" / "epistemic_rag.sqlite"
DEFAULT_SCRATCH = EXPEDITION_ROOT / "scratch"

TRANSFERRED_TO_F0: frozenset[str] = frozenset((
    "astrophysics-lane-emden-polytrope-certs",
    "atomic-hydrogen-runge-lenz-so4-certs",
    "blackbody-planck-wien-stefan-certs",
    "boltzmann-transport-chapman-enskog-certs",
    "classical-mechanics-euler-rigid-body-certs",
    "condensed-matter-hall-landau-levels-certs",
    "electrodynamics-multipole-larmor-certs",
    "electromagnetics-maxwell-certs",
    "fluid-compressible-shock-certs",
    "fluid-navier-stokes-poiseuille-certs",
    "fluid-vortex-certs",
    "fokker-planck-langevin-fluctuation-certs",
    "general-relativity-schwarzschild-geodesic-certs",
    "geophysical-coriolis-rossby-certs",
    "hydrodynamics-shallow-water-kdv-certs",
    "ising-transfer-matrix-onsager-certs",
    "magnetohydrodynamics-alfven-certs",
    "nuclear-binding-qvalue-decay-certs",
    "orbital-celestial-certs",
    "plasma-debye-langmuir-landau-certs",
    "quantum-angular-clebsch-gordan-certs",
    "quantum-harmonic-ladder-coherent-certs",
    "quantum-optics-cavity-certs",
    "quantum-scattering-transfer-certs",
    "quantum-statistics-fermi-bose-debye-certs",
    "radiative-transfer-chandrasekhar-certs",
    "solid-state-bloch-tightbinding-certs",
    "special-relativity-compton-doppler-certs",
    "special-relativity-lorentz-rapidity-certs",
    "statistical-mechanics-virial-mayer-cluster-certs",
    "thermodynamics-clausius-vdw-phase-certs",
    "thermodynamics-cycles-certs",
))

_PRIVATE_CONTENT_RE = re.compile(
    r"(?:wc-opti|wc-spec|wc-showcase|halo-private|orthtriad|blueprint-quotes"
    r"|white\s*circle\s+halo|private-data/blueprint)",
    re.IGNORECASE,
)
_PRIVATE_NAME_RE = re.compile(r"(?:HALO|WC_|B24_OPENAI_ALGO_PHYS)", re.IGNORECASE)
_GH_REPO_RE = re.compile(
    r"https://github\.com/(Foundation-0|Moissanite-Labs|aska-physical|siliconcordat|Proven-Commons)/([A-Za-z0-9._-]+)"
)
_HEADING_RE = re.compile(r"^#\s+(.+?)\s*$")
_CERT_PASS_RE = re.compile(
    r"\b(?:PASS|SHA256SUMS|leanchecker|0-bit|zero differing bits|Lean\s*4|exact rational)\b",
    re.IGNORECASE,
)


def _canonicalize_github_url(org: str, repo: str) -> tuple[str, str, str]:
    clean_repo = repo.rstrip(".,;:)`\"'").removesuffix(".git")
    canon_org = "Foundation-0" if (org == "aska-physical" and clean_repo in TRANSFERRED_TO_F0) else org
    return canon_org, clean_repo, f"https://github.com/{canon_org}/{clean_repo}"


def _rewrite_transferred_urls(text: str) -> str:
    def _repl(match: re.Match[str]) -> str:
        org, repo = match.group(1), match.group(2)
        clean_repo = repo.rstrip(".,;:)`\"'")
        suffix = repo[len(clean_repo):]
        base_repo = clean_repo.removesuffix(".git")
        if org == "aska-physical" and base_repo in TRANSFERRED_TO_F0:
            return f"https://github.com/Foundation-0/{clean_repo}{suffix}"
        return match.group(0)

    return _GH_REPO_RE.sub(_repl, text)


def _clean_summary(raw_text: str, max_chars: int = 1800) -> tuple[str, str]:
    rewritten = _rewrite_transferred_urls(raw_text)
    scrubbed = erg.scrub_host_paths(rewritten)
    lines = [ln.strip() for ln in scrubbed.splitlines() if ln.strip()]
    title = ""
    body_lines: list[str] = []
    for ln in lines:
        if not title:
            m = _HEADING_RE.match(ln)
            if m:
                title = m.group(1).strip()
                continue
        body_lines.append(ln)
    summary = " | ".join(body_lines)
    summary = re.sub(r"\s+", " ", summary).strip()
    if len(summary) > max_chars:
        summary = summary[: max_chars - 3].rstrip() + "..."
    return title, summary


def _load_existing_non_astra(db_path: Path) -> tuple[dict[str, str], dict[str, dict[str, Any]], dict[tuple[str, str, str], dict[str, Any]], dict[str, tuple[int, ...]]]:
    erg.require_ok(db_path.is_file(), "DB_NOT_FOUND", f"missing sqlite db: {db_path.name}")
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
        nodes: dict[str, dict[str, Any]] = {}
        for row in conn.execute(
            "SELECT id, node_type, org, title, summary, url, operator_tags_json, obstruction_tags_json, "
            "is_verified_cert, web_hit_count FROM nodes ORDER BY id"
        ):
            nid = str(row[0])
            if nid.startswith("astra:"):
                continue
            nodes[nid] = {
                "id": nid,
                "node_type": str(row[1]),
                "org": str(row[2]),
                "title": str(row[3]),
                "summary": str(row[4]),
                "url": str(row[5]),
                "operator_tags": list(json.loads(row[6])),
                "obstruction_tags": list(json.loads(row[7])),
                "is_verified_cert": int(row[8]),
                "web_hit_count": int(row[9]),
            }
        edges: dict[tuple[str, str, str], dict[str, Any]] = {}
        for src, dst, etype, wn, wd in conn.execute(
            "SELECT src, dst, edge_type, weight_num, weight_den FROM edges ORDER BY src, dst, edge_type"
        ):
            if src.startswith("astra:") or dst.startswith("astra:"):
                continue
            if src in nodes and dst in nodes:
                edges[(str(src), str(dst), str(etype))] = {
                    "src": str(src),
                    "dst": str(dst),
                    "edge_type": str(etype),
                    "weight_num": int(wn),
                    "weight_den": int(wd),
                }
        dense_vectors: dict[str, tuple[int, ...]] = {}
        dense_dim = int(meta.get("dense_dim", "0"))
        if dense_dim > 0:
            for nid, _mname, dim, blob in conn.execute("SELECT node_id, model_name, dim, vec_i16 FROM dense_embeddings"):
                if str(nid) in nodes and int(dim) == dense_dim:
                    dense_vectors[str(nid)] = erg.unpack_i16_vector(blob, int(dim))
    finally:
        conn.close()
    return meta, nodes, edges, dense_vectors


def ingest_astra_receipts(db_path: Path, scratch_dir: Path, *, built_utc: str | None = None) -> dict[str, Any]:
    meta, node_map, edge_map, dense_vectors = _load_existing_non_astra(db_path)
    base_node_count = len(node_map)
    base_edge_count = len(edge_map)

    def _put_edge(src: str, dst: str, edge_type: str, weight: Fraction) -> None:
        if src == dst or src not in node_map or dst not in node_map:
            return
        key = (src, dst, edge_type)
        prev = edge_map.get(key)
        if prev is None or Fraction(prev["weight_num"], prev["weight_den"]) < weight:
            edge_map[key] = {
                "src": src,
                "dst": dst,
                "edge_type": edge_type,
                "weight_num": weight.numerator,
                "weight_den": weight.denominator,
            }

    receipt_files = sorted(scratch_dir.glob("FINDINGS_ASTRA_*.md"))
    ingested: list[str] = []
    skipped_private: list[str] = []
    org_counts: dict[str, int] = {}
    transferred_url_rewrites = 0

    for fpath in receipt_files:
        raw_text = fpath.read_text(encoding="utf-8", errors="replace")
        if _PRIVATE_NAME_RE.search(fpath.name) or _PRIVATE_CONTENT_RE.search(raw_text):
            skipped_private.append(fpath.name)
            continue
        if erg._SECRET_RE.search(raw_text):
            skipped_private.append(fpath.name)
            continue

        nid = f"astra:{fpath.stem.lower()}"
        org = "expedition"
        url = ""
        matched_repo_node = ""
        m_gh = _GH_REPO_RE.search(raw_text)
        if m_gh is not None:
            raw_org, raw_repo = m_gh.group(1), m_gh.group(2)
            canon_org, clean_repo, canon_url = _canonicalize_github_url(raw_org, raw_repo)
            if raw_org == "aska-physical" and canon_org == "Foundation-0":
                transferred_url_rewrites += 1
            org = canon_org
            url = canon_url
            cand_repo_id = f"repo:{canon_org}/{clean_repo}"
            if cand_repo_id in node_map:
                matched_repo_node = cand_repo_id

        title, summary = _clean_summary(raw_text, max_chars=1800)
        if not title:
            title = fpath.stem
        full_scrubbed = erg.scrub_host_paths(_rewrite_transferred_urls(raw_text))
        ops, obs = erg.extract_rag_fingerprints(f"{fpath.stem} {title}\n{full_scrubbed}")
        is_cert = 1 if _CERT_PASS_RE.search(full_scrubbed) else 0

        node = {
            "id": nid,
            "node_type": "track",
            "org": org,
            "title": title,
            "summary": summary,
            "url": url,
            "operator_tags": sorted(set(ops)),
            "obstruction_tags": sorted(set(obs)),
            "is_verified_cert": is_cert,
            "web_hit_count": len(ops) + len(obs),
        }
        erg.validate_rag_node(node)
        node_map[nid] = node
        ingested.append(nid)
        org_counts[org] = org_counts.get(org, 0) + 1

        op_w = Fraction(2, 1)
        for op in node["operator_tags"]:
            _put_edge(nid, f"op:{op}", "PROVES_OPERATOR", op_w)
            _put_edge(f"op:{op}", nid, "PROVES_OPERATOR", op_w)
        for ob in node["obstruction_tags"]:
            _put_edge(nid, f"obs:{ob}", "OBSTRUCTS", op_w)
            _put_edge(f"obs:{ob}", nid, "OBSTRUCTS", op_w)
        if matched_repo_node:
            _put_edge(nid, matched_repo_node, "INTERPOSES_WITH", Fraction(1, 1))
            _put_edge(matched_repo_node, nid, "INTERPOSES_WITH", Fraction(1, 1))

    nodes_sorted = [node_map[k] for k in sorted(node_map)]
    edges_sorted = [edge_map[k] for k in sorted(edge_map)]
    valid_ids = frozenset(node_map)
    for edge in edges_sorted:
        erg.validate_rag_edge(edge, valid_ids)

    source_sha = meta["source_index_sha256"]
    graph_sha = erg.compute_graph_sha256(nodes_sorted, edges_sorted, source_sha)
    graph_data = {
        "schema_version": erg.SCHEMA_VERSION,
        "source_index_sha256": source_sha,
        "built_utc": built_utc or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "graph_sha256": graph_sha,
        "nodes": nodes_sorted,
        "edges": edges_sorted,
    }
    erg.write_rag_sqlite(
        graph_data,
        db_path,
        dense_model=meta.get("dense_model", "none"),
        dense_dim=int(meta.get("dense_dim", "0")),
        dense_vectors=dense_vectors if dense_vectors else None,
    )
    verify_res = erg.verify_rag_sqlite(db_path)

    # Full-DB privacy & host-path verification
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        priv_hits = 0
        home_hits = 0
        for row in conn.execute("SELECT id, title, summary, url FROM nodes"):
            joined = " ".join(str(x) for x in row)
            if _PRIVATE_CONTENT_RE.search(joined):
                priv_hits += 1
            if "/home/" in joined or "/Users/" in joined:
                home_hits += 1
    finally:
        conn.close()

    erg.require_ok(priv_hits == 0, "WC_PRIV_LEAK", f"private hits in db: {priv_hits}")
    erg.require_ok(home_hits == 0, "HOME_PATH_LEAK", f"host path hits in db: {home_hits}")

    return {
        "status": "PASS",
        "db_path": str(db_path.relative_to(EXPEDITION_ROOT)),
        "db_sha256": hashlib.sha256(db_path.read_bytes()).hexdigest(),
        "graph_sha256": graph_sha,
        "base_nodes": base_node_count,
        "base_edges": base_edge_count,
        "astra_files_found": len(receipt_files),
        "astra_ingested": len(ingested),
        "astra_skipped_private": skipped_private,
        "transferred_url_rewrites": transferred_url_rewrites,
        "astra_org_counts": dict(sorted(org_counts.items())),
        "total_nodes": len(nodes_sorted),
        "total_edges": len(edges_sorted),
        "wc_priv_hits": priv_hits,
        "home_path_hits": home_hits,
        "verify_rag_sqlite": verify_res,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Batch-ingest public FINDINGS_ASTRA_*.md receipts into epistemic_rag.sqlite.")
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--scratch", type=Path, default=DEFAULT_SCRATCH)
    parser.add_argument("--out-json", type=Path, default=None)
    args = parser.parse_args(argv)
    res = ingest_astra_receipts(args.db, args.scratch)
    rendered = json.dumps(res, indent=2, sort_keys=True)
    if args.out_json is not None:
        args.out_json.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
