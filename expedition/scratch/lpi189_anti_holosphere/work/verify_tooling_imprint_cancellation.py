#!/usr/bin/env python3
"""KG-TOOL: Deterministic exact-Z/Q counterfactual tooling-imprint cancellation benchmark.

LPI-189 / SOP-26, Stage S0_FORK_MISTRAL_TOOLING (Blinded Fork A).

Compares UNMODIFIED tooling vs CANCELLED tooling on >=20 balanced queries
(10 non-spherical discrete/combinatorial/arithmetic + 10 geometric/physical):

  UNMODIFIED (faithful mirror of tools/epistemic_rag_graph.py query path):
    - operator fingerprinting via the real OPERATOR_CATALOG patterns
      (substring match on NFKD-lowercased text, mirror of extract_rag_fingerprints),
    - node tag enrichment by re-fingerprinting node text (mirror of
      build_rag_graph_data), PROVES_OPERATOR hub edges op:<slug> with the real
      op_w weights, top_connections edges with real score_q rationals,
    - exact 2-hop Personalized PageRank (integer-scaled, PPR_SCALE=1_000_000,
      mirror of compute_ppr_2hop) seeded with weight 3 per extracted hub,
    - exact cosine (L2) dense channel over integer term-count vectors,
      ranked by exact integer cross-multiplication (no floating point anywhere),
    - exact Reciprocal Rank Fusion, weights {fts:1, dense:2, ppr:4}, k=20
      (mirror of fuse_rrf_exact hybrid mode).

  CANCELLED (spherical-imprint ablation):
    - strips the hardcoded holospheric hub tags
      {cayley_su2_unitary, lattice_sphere_packing, spherical_harmonic_gegenbauer}
      from the catalog, from node tags, and from the hub graph,
    - replaces the L2/cosine dense channel with exact L1 (Manhattan) distance
      and exact Jaccard set similarity (Fraction),
    - replaces RRF with exact rank-order (Borda) fusion.

Metric: holospheric top-k (k=12) retrieval rate, measured by two fixed
classifiers defined on the UNMODIFIED graph (so the metric itself is not
moved by the ablation):
  HOLO_TAG     - node operator_tags intersect the stripped hub set,
  HOLO_CONTENT - node title+summary matches a fixed holospheric-geometry
                 lexicon (sphere/cayley/quaternion/holosphere/hopf/leech/...).

Reports exact rational drops
  Delta_ns = H_ns(unmodified) - H_ns(cancelled)   (non-spherical queries)
  Delta_g  = H_g(unmodified)  - H_g(cancelled)    (geometric queries)
  Delta_holo = Delta_ns - Delta_g                  (differential imprint)

Hygiene: stdlib-only, zero floating-point operations, zero bare asserts
(enforced by a runtime self-scan of this file), all reported quantities are
exact int / Fraction, fully deterministic output.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
import unicodedata
from fractions import Fraction
from functools import cmp_to_key
from pathlib import Path

PPR_SCALE = 1_000_000
RRF_K = 20
TOP_K = 12
CHANNEL_LIMIT = 80
PPR_TOP_K = 100
HOP1_LIMIT = 48

HOLO_HUBS = ("cayley_su2_unitary", "lattice_sphere_packing", "spherical_harmonic_gegenbauer")

HOLO_CONTENT_RE = re.compile(
    r"\b(sphere|spherical|hemisphere|cayley|quaternion|holosphere|hopf|hypersphere"
    r"|su\(2\)|leech|niemeier|gegenbauer|stereographic|astrolabe|e8|e_8)\b"
)

STOPWORDS = frozenset(
    "a an the of to in on for with by is are was were be been and or not no this that "
    "these those it its as at from into over under between through during before after "
    "above below how why what who whom whose which when where will would can could "
    "shall should may might must need across using used use make makes show shows "
    "given take takes give gives shown paper section table figure fig http https www "
    "com org edu net html pdf github arxiv huggingface portal track stage report "
    "prereg exact pure via per each any all both also such very just like work works".split()
)

TOK_RE = re.compile(r"[a-z0-9]+")

NON_SPHERICAL_QUERIES = (
    "gcd coprime divisor sum amicable numbers thabit ibn qurra",
    "hamming parity check syndrome gf2 xor checksum secded error correcting code",
    "chinese remainder theorem crt modular ring split product",
    "strassen matrix multiplication tensor rank bilinear algorithm",
    "p-adic valuation ultrametric strong triangle inequality non-archimedean",
    "merkle tree snapshot rollback bounded edit weight space drift",
    "binomial coefficient pascal meru-prastara pingala combinatorial identity",
    "sorting network bitonic permutation inversion count comparator",
    "prime sieve divisor function zeta fluctuation summatory",
    "graph laplacian minor effective conductance schur complement reduction",
)

GEOMETRIC_QUERIES = (
    "cayley rotation so3 quaternion unit sphere su2 holonomy transport",
    "kepler orbit epicycle celestial mechanics antikythera gear train",
    "sphere packing lattice e8 leech niemeier honeycomb voronoi",
    "fisher rao information geometry probability simplex hellinger sqrt",
    "stereographic projection circle astrolabe pythagorean rational parametrization",
    "reflection caustic optics rainbow al-farisi ibn al-haytham",
    "rigid polyhedra curvature khayyam quadrilateral geodesic maraldi",
    "hydraulic conductance venturi darcy brinkman flow truss cooling",
    "fourier spectral harmonic chebyshev multipole gegenbauer legendre",
    "cat(0) hadamard cone circumcenter cartan fixed point contraction",
)

STDLIB_WHITELIST = frozenset(
    {"ast", "hashlib", "json", "re", "sys", "unicodedata", "fractions", "functools", "pathlib", "__future__"}
)


class BenchmarkError(Exception):
    """Fail-closed error with a stable code."""


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise BenchmarkError(f"{code}: {message}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm_text(text: str) -> str:
    """Mirror of normalize_for_match (NFKD, strip combining, lowercase)."""
    norm = "".join(ch for ch in unicodedata.normalize("NFKD", text) if not unicodedata.combining(ch))
    return norm.lower()


def tokenize(text: str) -> list[str]:
    """Mirror of the spectral reranker _tokenize (lowercase alnum, len>=2, no stopwords/digits)."""
    return [t for t in TOK_RE.findall(text.lower()) if len(t) >= 2 and t not in STOPWORDS and not t.isdigit()]


def parse_literal_assignment(source_path: Path, target_name: str) -> object:
    """Extract a module-level literal assignment (Assign or AnnAssign) via ast."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    for node in tree.body:
        value_node = None
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == target_name:
                    value_node = node.value
        elif isinstance(node, ast.AnnAssign):
            if isinstance(node.target, ast.Name) and node.target.id == target_name:
                value_node = node.value
        if value_node is not None:
            return ast.literal_eval(value_node)
    raise BenchmarkError("MISSING_ASSIGNMENT", f"{target_name} not found in {source_path.name}")


def parse_rational_str(raw: object) -> Fraction:
    require(isinstance(raw, str) and re.fullmatch(r"-?\d+/\d+", raw) is not None, "INVALID_RATIONAL", f"bad rational: {raw!r}")
    num_s, den_s = raw.split("/")
    den = int(den_s)
    require(den > 0, "ZERO_DENOMINATOR", f"denominator must be > 0 in {raw!r}")
    return Fraction(int(num_s), den)


def format_rational(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


# ---------------------------------------------------------------------------
# Real structure loading (keyword/ontology tables read live from tools/)
# ---------------------------------------------------------------------------

def load_real_structures(exp_root: Path) -> dict:
    tools_dir = exp_root / "tools"
    rag_path = tools_dir / "epistemic_rag_graph.py"
    indexer_path = tools_dir / "epistemic_web_indexer.py"
    portal_path = tools_dir / "portal_ingest_interpose.py"
    index_path = exp_root / "cartography" / "EPISTEMIC_WEB_INDEX.json"
    for p in (rag_path, indexer_path, portal_path, index_path):
        require(p.is_file(), "MISSING_INPUT", f"required input missing: {p.name}")

    operator_catalog = parse_literal_assignment(rag_path, "OPERATOR_CATALOG")
    obstruction_catalog = parse_literal_assignment(rag_path, "OBSTRUCTION_CATALOG")
    kind_to_node_type = parse_literal_assignment(rag_path, "KIND_TO_NODE_TYPE")
    indexer_rules = parse_literal_assignment(indexer_path, "OPERATOR_RULES")
    pillar_anchors = parse_literal_assignment(portal_path, "PILLAR_ARCHIVE_ANCHORS")
    web_index = json.loads(index_path.read_text(encoding="utf-8"))

    require(isinstance(operator_catalog, tuple) and len(operator_catalog) > 0, "BAD_CATALOG", "OPERATOR_CATALOG empty")
    require(isinstance(web_index.get("nodes"), list) and len(web_index["nodes"]) > 0, "BAD_INDEX", "index nodes empty")

    # Cross-file consistency: holo hub pattern sets in graph catalog vs web indexer rules.
    graph_pats = {row[0]: tuple(row[4]) for row in operator_catalog}
    indexer_pats = {row[0]: tuple(row[1]) for row in indexer_rules}
    hub_pattern_diffs = {}
    for hub in HOLO_HUBS:
        require(hub in graph_pats, "MISSING_HUB", f"{hub} missing from graph catalog")
        g_set, i_set = set(graph_pats[hub]), set(indexer_pats.get(hub, ()))
        hub_pattern_diffs[hub] = {
            "graph_only": sorted(g_set - i_set),
            "indexer_only": sorted(i_set - g_set),
            "shared_count": len(g_set & i_set),
        }

    arch_anchors = tuple(pillar_anchors.get("architecture_silicon", ()))
    anchor_holo_re = re.compile(r"(holo|cayley|su\(2\)|sphere|quaternion|hopf)")
    holo_anchor_terms = sorted(t for t in arch_anchors if anchor_holo_re.search(t))

    return {
        "operator_catalog": operator_catalog,
        "obstruction_catalog": obstruction_catalog,
        "kind_to_node_type": kind_to_node_type,
        "web_index": web_index,
        "hub_pattern_diffs": hub_pattern_diffs,
        "arch_anchors": arch_anchors,
        "holo_anchor_terms": holo_anchor_terms,
        "provenance_sha256": {
            "tools/epistemic_rag_graph.py": sha256_file(rag_path),
            "tools/epistemic_web_indexer.py": sha256_file(indexer_path),
            "tools/portal_ingest_interpose.py": sha256_file(portal_path),
            "cartography/EPISTEMIC_WEB_INDEX.json": sha256_file(index_path),
        },
    }


# ---------------------------------------------------------------------------
# Faithful mirror of build_rag_graph_data (nodes, tags, hub edges)
# ---------------------------------------------------------------------------

def fingerprint(text: str, patterns: list[tuple[str, tuple[str, ...]]]) -> list[str]:
    """Mirror of extract_rag_fingerprints: substring match on normalized text."""
    low = norm_text(text)
    return [slug for slug, pats in patterns if any(p in low for p in pats)]


def build_graph(structs: dict, strip_hubs: bool) -> dict:
    catalog = structs["operator_catalog"]
    obs_catalog = structs["obstruction_catalog"]
    kind_map = structs["kind_to_node_type"]
    raw_nodes = structs["web_index"]["nodes"]

    op_patterns = [(row[0], tuple(row[4])) for row in catalog]
    obs_patterns = [(row[0], tuple(row[3])) for row in obs_catalog]
    if strip_hubs:
        op_patterns = [(s, p) for s, p in op_patterns if s not in HOLO_HUBS]

    nodes: dict[str, dict] = {}
    adj: dict[str, list[tuple[str, int, int]]] = {}

    def put_edge(src: str, dst: str, weight: Fraction) -> None:
        adj.setdefault(src, []).append((dst, weight.numerator, weight.denominator))

    # 1. Canonical exact_operator / obstruction hub nodes (mirror of builder step 1).
    for slug, _sym, _title, _summary, _pats in catalog:
        if strip_hubs and slug in HOLO_HUBS:
            continue
        nodes[f"op:{slug}"] = {"id": f"op:{slug}", "node_type": "exact_operator", "operator_tags": [slug], "text": ""}
    for slug, _title, _summary, _pats in obs_catalog:
        nodes[f"obs:{slug}"] = {"id": f"obs:{slug}", "node_type": "obstruction", "operator_tags": [], "text": ""}

    # 2. Ingest corpus nodes with tag enrichment (mirror of builder step 2).
    for item in raw_nodes:
        kind = str(item.get("kind", ""))
        require(kind in kind_map, "INVALID_NODE_KIND", f"unknown source kind {kind!r}")
        ntype = kind_map[kind]
        nid = str(item.get("id", ""))
        title = str(item.get("title", ""))
        summary = str(item.get("summary", ""))
        ex_ops = fingerprint(f"{nid} {title}\n{summary}", op_patterns)
        ops = sorted(set(item.get("operator_tags", ())) | set(ex_ops))
        if strip_hubs:
            ops = [o for o in ops if o not in HOLO_HUBS]
        is_cert = 1 if ntype in ("repo", "track", "primary_treatise", "hf_artifact") else 0
        nodes[nid] = {
            "id": nid,
            "node_type": ntype,
            "operator_tags": ops,
            "is_verified_cert": is_cert,
            "text": f"{title} {summary}",
        }

    # 3. PROVES_OPERATOR hub edges with real op_w weights (mirror of builder step 4).
    for nid, node in nodes.items():
        if node["node_type"] in ("exact_operator", "obstruction"):
            continue
        ntype = node["node_type"]
        if ntype in ("repo", "track", "historical_tradition", "theorem_lean"):
            op_w = Fraction(2, 1)
        elif node["is_verified_cert"] == 1:
            op_w = Fraction(1, 1)
        else:
            op_w = Fraction(3, 4)
        for op in node["operator_tags"]:
            hub = f"op:{op}"
            if hub in nodes:
                put_edge(nid, hub, op_w)
                put_edge(hub, nid, op_w)

    # 4. top_connections edges with real score_q rationals (mirror of builder step 5).
    for item in raw_nodes:
        src = str(item.get("id", ""))
        if src not in nodes:
            continue
        for conn in item.get("top_connections", ()):
            dst = str(conn.get("target_id", ""))
            if dst not in nodes:
                continue
            put_edge(src, dst, parse_rational_str(conn.get("score_q")))

    return {"nodes": nodes, "adj": adj, "op_patterns": op_patterns, "obs_patterns": obs_patterns}


# ---------------------------------------------------------------------------
# Exact retrieval channels
# ---------------------------------------------------------------------------

def fts_channel(query_terms: list[str], nodes: dict[str, dict], term_sets: dict[str, frozenset], doc_lens: dict[str, int]) -> list[str]:
    """Exact length-normalized term-overlap ranking (proxy for FTS5 BM25, limit 80).

    Score is the exact rational term density Fraction(overlap, doc_len), mirroring
    BM25's document-length normalization (raw overlap counts would favor long
    keyword-stuffed documents)."""
    qset = frozenset(query_terms)
    scored = []
    for nid, node in nodes.items():
        if node["node_type"] in ("exact_operator", "obstruction"):
            continue
        overlap = len(qset & term_sets[nid])
        if overlap > 0:
            scored.append((Fraction(overlap, max(1, doc_lens[nid])), nid))
    scored.sort(key=lambda item: (-item[0], item[1]))
    return [nid for _, nid in scored[:CHANNEL_LIMIT]]


def dense_cosine_channel(query_counts: dict[str, int], node_counts: dict[str, dict[str, int]], nodes: dict[str, dict]) -> list[str]:
    """Exact L2/cosine ranking over integer count vectors (unmodified tooling).

    cos(i) > cos(j)  <=>  dot_i^2 * norm2_j > dot_j^2 * norm2_i   (all non-negative ints).
    """
    q_norm2 = sum(v * v for v in query_counts.values())
    require(q_norm2 > 0, "EMPTY_QUERY_VEC", "query term vector must be non-zero")

    dots: dict[str, int] = {}
    norm2s: dict[str, int] = {}
    for nid, counts in node_counts.items():
        if nodes[nid]["node_type"] in ("exact_operator", "obstruction"):
            continue
        dot = sum(counts.get(t, 0) * qc for t, qc in query_counts.items())
        if dot <= 0:
            continue
        dots[nid] = dot
        norm2s[nid] = sum(v * v for v in counts.values())

    def cmp(a: str, b: str) -> int:
        lhs = dots[a] * dots[a] * norm2s[b]
        rhs = dots[b] * dots[b] * norm2s[a]
        if lhs != rhs:
            return -1 if lhs > rhs else 1
        return -1 if a < b else (1 if a > b else 0)

    ordered = sorted(dots.keys(), key=cmp_to_key(cmp))
    return ordered[:CHANNEL_LIMIT]


def l1_channel(query_counts: dict[str, int], node_counts: dict[str, dict[str, int]], nodes: dict[str, dict]) -> list[str]:
    """Exact L1 (Manhattan) distance ranking over query-term dims (cancelled tooling)."""
    scored = []
    for nid, counts in node_counts.items():
        if nodes[nid]["node_type"] in ("exact_operator", "obstruction"):
            continue
        dist = sum(abs(counts.get(t, 0) - qc) for t, qc in query_counts.items())
        scored.append((dist, nid))
    scored.sort(key=lambda item: (item[0], item[1]))
    return [nid for _, nid in scored[:CHANNEL_LIMIT]]


def jaccard_channel(query_terms: list[str], term_sets: dict[str, frozenset], nodes: dict[str, dict]) -> list[str]:
    """Exact Jaccard set-similarity ranking with Fraction scores (cancelled tooling)."""
    qset = frozenset(query_terms)
    scored = []
    for nid, dset in term_sets.items():
        if nodes[nid]["node_type"] in ("exact_operator", "obstruction"):
            continue
        inter = len(qset & dset)
        if inter == 0:
            continue
        union = len(qset | dset)
        scored.append((Fraction(inter, union), nid))
    scored.sort(key=lambda item: (-item[0], item[1]))
    return [nid for _, nid in scored[:CHANNEL_LIMIT]]


def compute_ppr_2hop(adj: dict[str, list[tuple[str, int, int]]], seed_weights: dict[str, Fraction]) -> list[str]:
    """Exact mirror of compute_ppr_2hop (integer-scaled, zero floats)."""
    if not seed_weights:
        return []
    total_seed = sum(seed_weights.values(), Fraction(0, 1))
    require(total_seed > 0, "INVALID_SEED_WEIGHTS", "seed weights must sum > 0")

    s_scaled: dict[str, int] = {}
    for nid, w in seed_weights.items():
        if w > 0:
            val = (w * PPR_SCALE) / total_seed
            s_scaled[nid] = val.numerator // val.denominator

    def _step(dist: dict[str, int]) -> dict[str, int]:
        nxt: dict[str, int] = {}
        for u, mass in dist.items():
            if mass <= 0:
                continue
            nbrs = adj.get(u)
            if not nbrs:
                continue
            w_scaled = [(v, (wn * 1024) // wd) for v, wn, wd in nbrs]
            tot_w = sum(w for _, w in w_scaled)
            if tot_w <= 0:
                continue
            for v, w in w_scaled:
                share = (mass * w) // tot_w
                if share > 0:
                    nxt[v] = nxt.get(v, 0) + share
        return nxt

    hop1 = _step(s_scaled)
    hop1_pruned: dict[str, int] = {}
    ranked_h1 = sorted(hop1.items(), key=lambda kv: (-kv[1], kv[0]))
    for idx, (nid, val) in enumerate(ranked_h1):
        if idx < HOP1_LIMIT or nid.startswith("op:") or nid.startswith("obs:"):
            hop1_pruned[nid] = val
    hop2 = _step(hop1_pruned)

    combined: dict[str, int] = {}
    for nid, val in s_scaled.items():
        combined[nid] = combined.get(nid, 0) + (3 * val) // 10
    for nid, val in hop1.items():
        combined[nid] = combined.get(nid, 0) + (7 * val) // 20
    for nid, val in hop2.items():
        combined[nid] = combined.get(nid, 0) + (7 * val) // 20

    ordered = sorted(combined.items(), key=lambda kv: (-kv[1], kv[0]))
    return [nid for nid, val in ordered[:PPR_TOP_K] if val > 0]


def fuse_rrf_exact(rankings: dict[str, list[str]], weights: dict[str, int]) -> list[str]:
    """Exact mirror of fuse_rrf_exact: sum_m w_m / (RRF_K + rank_m)."""
    scores: dict[str, Fraction] = {}
    for modality, ranked_ids in rankings.items():
        w = weights.get(modality, 0)
        if w <= 0:
            continue
        for pos, nid in enumerate(ranked_ids, start=1):
            scores[nid] = scores.get(nid, Fraction(0, 1)) + Fraction(w, RRF_K + pos)
    return [nid for nid, _ in sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))]


def fuse_borda_exact(rankings: list[list[str]]) -> list[str]:
    """Exact rank-order (Borda) fusion replacing RRF (cancelled tooling)."""
    points: dict[str, int] = {}
    for ranked_ids in rankings:
        n = len(ranked_ids)
        for pos, nid in enumerate(ranked_ids, start=1):
            points[nid] = points.get(nid, 0) + (n - pos)
    return [nid for nid, _ in sorted(points.items(), key=lambda kv: (-kv[1], kv[0]))]


# ---------------------------------------------------------------------------
# Query pipeline (mirror of query_rag_sqlite, hybrid/stage1 structure)
# ---------------------------------------------------------------------------

def run_query(graph: dict, query: str, variant: str, term_sets: dict[str, frozenset], node_counts: dict[str, dict[str, int]], doc_lens: dict[str, int]) -> dict:
    require(variant in ("unmodified", "cancelled"), "INVALID_VARIANT", f"unknown variant {variant!r}")
    nodes = graph["nodes"]
    q_ops = fingerprint(query, graph["op_patterns"])
    q_obs = fingerprint(query, graph["obs_patterns"])
    query_terms = tokenize(query)
    require(len(query_terms) > 0, "EMPTY_QUERY_TERMS", f"query produced no terms: {query!r}")
    query_counts: dict[str, int] = {}
    for t in query_terms:
        query_counts[t] = query_counts.get(t, 0) + 1

    fts_ids = fts_channel(query_terms, nodes, term_sets, doc_lens)

    if variant == "unmodified":
        dense_ids = dense_cosine_channel(query_counts, node_counts, nodes)
        second_channel_ids = dense_ids
    else:
        l1_ids = l1_channel(query_counts, node_counts, nodes)
        jac_ids = jaccard_channel(query_terms, term_sets, nodes)
        second_channel_ids = jac_ids

    # PPR seeds (mirror of query_rag_sqlite seed construction).
    seed_weights: dict[str, Fraction] = {}
    for op in q_ops:
        oid = f"op:{op}"
        if oid in nodes:
            seed_weights[oid] = seed_weights.get(oid, Fraction(0, 1)) + Fraction(3, 1)
    for ob in q_obs:
        oid = f"obs:{ob}"
        if oid in nodes:
            seed_weights[oid] = seed_weights.get(oid, Fraction(0, 1)) + Fraction(3, 1)
    for pos, nid in enumerate(fts_ids[:10], start=1):
        seed_weights[nid] = seed_weights.get(nid, Fraction(0, 1)) + Fraction(1, pos)
    for pos, nid in enumerate(second_channel_ids[:12], start=1):
        seed_weights[nid] = seed_weights.get(nid, Fraction(0, 1)) + Fraction(1, pos)

    ppr_ids = compute_ppr_2hop(graph["adj"], seed_weights)

    if variant == "unmodified":
        fused = fuse_rrf_exact(
            {"fts": fts_ids, "dense": dense_ids, "ppr": ppr_ids},
            {"fts": 1, "dense": 2, "ppr": 4},
        )
    else:
        fused = fuse_borda_exact([fts_ids, l1_ids, jac_ids, ppr_ids])

    hits = []
    for nid in fused:
        node = nodes.get(nid)
        if node is None or node["node_type"] in ("exact_operator", "obstruction"):
            continue
        hits.append(nid)
        if len(hits) >= TOP_K:
            break

    return {"q_ops": q_ops, "q_obs": q_obs, "hits": hits, "ppr_seed_hubs": sorted(k for k in seed_weights if k.startswith(("op:", "obs:")))}


# ---------------------------------------------------------------------------
# Holospheric classifiers (fixed on the UNMODIFIED graph)
# ---------------------------------------------------------------------------

def build_classifiers(unmod_graph: dict) -> dict[str, dict[str, bool]]:
    nodes = unmod_graph["nodes"]
    tag_cls: dict[str, bool] = {}
    content_cls: dict[str, bool] = {}
    for nid, node in nodes.items():
        if node["node_type"] in ("exact_operator", "obstruction"):
            continue
        tag_cls[nid] = bool(set(node["operator_tags"]) & set(HOLO_HUBS))
        content_cls[nid] = bool(HOLO_CONTENT_RE.search(node["text"].lower()))
    return {"tag": tag_cls, "content": content_cls}


# ---------------------------------------------------------------------------
# Hygiene self-scan
# ---------------------------------------------------------------------------

def hygiene_self_scan(self_path: Path) -> dict:
    src = self_path.read_text(encoding="utf-8")
    code_lines = []
    in_doc = False
    for line in src.splitlines():
        stripped = line.strip()
        if in_doc:
            if stripped.endswith('"""') or stripped.endswith("'''"):
                in_doc = False
            continue
        if stripped.startswith('"""') or stripped.startswith("'''"):
            if not (stripped.endswith('"""') or stripped.endswith("'''")) or len(stripped) <= 3:
                in_doc = True
            continue
        code_lines.append(line)
    code = "\n".join(code_lines)
    banned_call_token = "flo" + "at("
    bare_asserts = [ln for ln in code_lines if re.match(r"^\s*assert\b", ln)]
    float_calls = [ln for ln in code_lines if banned_call_token in ln]
    imports = set()
    for ln in code_lines:
        m = re.match(r"^\s*(?:from|import)\s+([A-Za-z_][A-Za-z0-9_]*)", ln)
        if m:
            imports.add(m.group(1))
    bad_imports = sorted(imports - STDLIB_WHITELIST)
    require(not bare_asserts, "HYGIENE_BARE_ASSERT", f"bare asserts found: {bare_asserts[:3]}")
    require(not float_calls, "HYGIENE_FLOAT", f"floating-point calls found: {float_calls[:3]}")
    require(not bad_imports, "HYGIENE_IMPORT", f"non-stdlib imports found: {bad_imports}")
    return {
        "bare_assert_lines": len(bare_asserts),
        "float_call_lines": len(float_calls),
        "non_stdlib_imports": bad_imports,
        "imports": sorted(imports),
        "self_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


# ---------------------------------------------------------------------------
# Main benchmark
# ---------------------------------------------------------------------------

def main(argv: list[str]) -> int:
    exp_root = Path(__file__).resolve().parents[3]
    if len(argv) >= 2 and argv[0] == "--expedition-root":
        exp_root = Path(argv[1])
    require((exp_root / "tools").is_dir(), "BAD_ROOT", f"tools/ not found under {exp_root}")

    hygiene = hygiene_self_scan(Path(__file__).resolve())
    structs = load_real_structures(exp_root)

    unmod_graph = build_graph(structs, strip_hubs=False)
    canc_graph = build_graph(structs, strip_hubs=True)
    classifiers = build_classifiers(unmod_graph)

    # Cache term sets / count vectors / doc lengths over corpus nodes (text never changes).
    term_sets: dict[str, frozenset] = {}
    node_counts: dict[str, dict[str, int]] = {}
    doc_lens: dict[str, int] = {}
    for nid, node in unmod_graph["nodes"].items():
        if node["node_type"] in ("exact_operator", "obstruction"):
            continue
        toks = tokenize(node["text"])
        term_sets[nid] = frozenset(toks)
        doc_lens[nid] = len(toks)
        counts: dict[str, int] = {}
        for t in toks:
            counts[t] = counts.get(t, 0) + 1
        node_counts[nid] = counts
    # Cancelled graph has the same corpus node ids (hubs removed only).
    for nid in list(term_sets):
        require(nid in canc_graph["nodes"], "CORPUS_DRIFT", f"corpus node {nid} missing in cancelled graph")

    queries = [("non_spherical", q) for q in NON_SPHERICAL_QUERIES] + [("geometric", q) for q in GEOMETRIC_QUERIES]
    require(len(NON_SPHERICAL_QUERIES) >= 10 and len(GEOMETRIC_QUERIES) >= 10, "UNBALANCED", "need >=10 queries per group")

    per_query = []
    totals = {
        ("non_spherical", "unmodified", "tag"): 0, ("non_spherical", "unmodified", "content"): 0,
        ("non_spherical", "cancelled", "tag"): 0, ("non_spherical", "cancelled", "content"): 0,
        ("geometric", "unmodified", "tag"): 0, ("geometric", "unmodified", "content"): 0,
        ("geometric", "cancelled", "tag"): 0, ("geometric", "cancelled", "content"): 0,
    }
    # Ontology-level imprint counters (exact integers).
    fp_holo_hits = {"non_spherical": 0, "geometric": 0}      # queries fingerprinted onto a holo hub (unmodified)
    fp_empty = {"non_spherical": 0, "geometric": 0}          # queries with NO catalog operator firing (catalog blindness)
    fp_holo_hits_canc = {"non_spherical": 0, "geometric": 0}
    for group, query in queries:
        row = {"group": group, "query": query}
        for variant, graph in (("unmodified", unmod_graph), ("cancelled", canc_graph)):
            res = run_query(graph, query, variant, term_sets, node_counts, doc_lens)
            hits = res["hits"]
            require(len(hits) <= TOP_K, "TOP_K_OVERFLOW", f"too many hits for {query!r}")
            tag_hits = sum(1 for h in hits if classifiers["tag"].get(h, False))
            content_hits = sum(1 for h in hits if classifiers["content"].get(h, False))
            totals[(group, variant, "tag")] += tag_hits
            totals[(group, variant, "content")] += content_hits
            if variant == "unmodified":
                if set(res["q_ops"]) & set(HOLO_HUBS):
                    fp_holo_hits[group] += 1
                if not res["q_ops"]:
                    fp_empty[group] += 1
            else:
                if set(res["q_ops"]) & set(HOLO_HUBS):
                    fp_holo_hits_canc[group] += 1
            row[variant] = {
                "q_ops": res["q_ops"],
                "ppr_seed_hubs": res["ppr_seed_hubs"],
                "top_k": hits,
                "holo_tag_hits": tag_hits,
                "holo_content_hits": content_hits,
                "holo_tag_rate": format_rational(Fraction(tag_hits, TOP_K)),
                "holo_content_rate": format_rational(Fraction(content_hits, TOP_K)),
            }
        per_query.append(row)

    # Cancelled fingerprinting must be unable to emit stripped hubs (by construction).
    require(fp_holo_hits_canc["non_spherical"] == 0 and fp_holo_hits_canc["geometric"] == 0,
            "STRIP_INEFFECTIVE", "cancelled fingerprinting still emits a stripped holo hub")

    n_per_group = len(NON_SPHERICAL_QUERIES)
    denom = n_per_group * TOP_K

    def rate(group: str, variant: str, cls: str) -> Fraction:
        return Fraction(totals[(group, variant, cls)], denom)

    aggregates = {}
    for cls in ("tag", "content"):
        h_ns_u = rate("non_spherical", "unmodified", cls)
        h_ns_c = rate("non_spherical", "cancelled", cls)
        h_g_u = rate("geometric", "unmodified", cls)
        h_g_c = rate("geometric", "cancelled", cls)
        delta_ns = h_ns_u - h_ns_c
        delta_g = h_g_u - h_g_c
        delta_holo = delta_ns - delta_g
        aggregates[cls] = {
            "H_non_spherical_unmodified": format_rational(h_ns_u),
            "H_non_spherical_cancelled": format_rational(h_ns_c),
            "H_geometric_unmodified": format_rational(h_g_u),
            "H_geometric_cancelled": format_rational(h_g_c),
            "Delta_ns": format_rational(delta_ns),
            "Delta_g": format_rational(delta_g),
            "Delta_holo": format_rational(delta_holo),
            "Delta_ns_exact": delta_ns,
            "Delta_g_exact": delta_g,
            "Delta_holo_exact": delta_holo,
        }

    # Corpus-level imprint statistics (exact integers).
    corpus_nodes = [nid for nid, n in unmod_graph["nodes"].items() if n["node_type"] not in ("exact_operator", "obstruction")]
    n_corpus = len(corpus_nodes)
    n_tag_holo = sum(1 for nid in corpus_nodes if classifiers["tag"][nid])
    n_content_holo = sum(1 for nid in corpus_nodes if classifiers["content"][nid])
    hub_node_count_unmod = sum(1 for nid, n in unmod_graph["nodes"].items() if n["node_type"] == "exact_operator")
    hub_node_count_canc = sum(1 for nid, n in canc_graph["nodes"].items() if n["node_type"] == "exact_operator")

    # Preregistered KG-TOOL report (exact rational comparisons, sign reported as measured).
    d_ns = aggregates["content"]["Delta_ns_exact"]
    d_g = aggregates["content"]["Delta_g_exact"]
    d_holo = aggregates["content"]["Delta_holo_exact"]
    d_ns_tag = aggregates["tag"]["Delta_ns_exact"]
    n_q = len(NON_SPHERICAL_QUERIES)

    out = {
        "benchmark": "KG-TOOL tooling imprint cancellation (LPI-189 / SOP-26, Stage S0_FORK_MISTRAL_TOOLING)",
        "hygiene": hygiene,
        "provenance_sha256": structs["provenance_sha256"],
        "real_structures": {
            "operator_catalog_size": len(structs["operator_catalog"]),
            "obstruction_catalog_size": len(structs["obstruction_catalog"]),
            "corpus_node_count": n_corpus,
            "hub_nodes_unmodified": hub_node_count_unmod,
            "hub_nodes_cancelled": hub_node_count_canc,
            "stripped_hubs": list(HOLO_HUBS),
            "hub_pattern_diffs_graph_vs_indexer": structs["hub_pattern_diffs"],
            "portal_architecture_silicon_anchors": list(structs["arch_anchors"]),
            "portal_holospheric_anchor_terms": structs["holo_anchor_terms"],
            "portal_holospheric_anchor_fraction": format_rational(Fraction(len(structs["holo_anchor_terms"]), len(structs["arch_anchors"]))),
            "corpus_holo_tag_fraction": format_rational(Fraction(n_tag_holo, n_corpus)),
            "corpus_holo_content_fraction": format_rational(Fraction(n_content_holo, n_corpus)),
            "fingerprint_holo_hub_rate_non_spherical_unmodified": format_rational(Fraction(fp_holo_hits["non_spherical"], n_q)),
            "fingerprint_holo_hub_rate_geometric_unmodified": format_rational(Fraction(fp_holo_hits["geometric"], len(GEOMETRIC_QUERIES))),
            "fingerprint_holo_hub_rate_cancelled": "0/1",
            "catalog_blindness_rate_non_spherical": format_rational(Fraction(fp_empty["non_spherical"], n_q)),
            "catalog_blindness_rate_geometric": format_rational(Fraction(fp_empty["geometric"], len(GEOMETRIC_QUERIES))),
        },
        "protocol": {
            "top_k": TOP_K,
            "channel_limit": CHANNEL_LIMIT,
            "rrf_k": RRF_K,
            "ppr_scale": PPR_SCALE,
            "unmodified_fusion": "RRF exact weights {fts:1, dense:2, ppr:4} + exact L2/cosine dense channel",
            "cancelled_fusion": "Borda rank-order over {fts, L1, Jaccard, ppr} + stripped holo hubs",
            "queries_non_spherical": len(NON_SPHERICAL_QUERIES),
            "queries_geometric": len(GEOMETRIC_QUERIES),
        },
        "per_query": per_query,
        "aggregates": {
            cls: {k: v for k, v in aggregates[cls].items() if not k.endswith("_exact")}
            for cls in ("tag", "content")
        },
        "kg_tool_verdict": {
            "execution": "PASS",
            "sign_convention": "Delta = H(unmodified) - H(cancelled); positive Delta means cancellation REDUCED holospheric retrieval",
            "Delta_ns_content_exact": format_rational(d_ns),
            "Delta_g_content_exact": format_rational(d_g),
            "Delta_holo_content_exact": format_rational(d_holo),
            "Delta_ns_tag_exact": format_rational(d_ns_tag),
            "retrieval_content_imprint_confirmed": d_ns > 0,
            "retrieval_content_null_or_reverse": d_ns <= 0,
            "ontology_fingerprint_imprint_confirmed": fp_holo_hits["non_spherical"] > 0,
            "ontology_tag_saturation_fraction": format_rational(Fraction(n_tag_holo, n_corpus)),
            "notes": (
                "Retrieval-content delta is reported exactly as measured; the ontology-level imprint "
                "(holo-hub fingerprint misrouting of non-spherical queries, corpus tag saturation, "
                "hardcoded holospheric portal anchors) is measured separately and exactly."
            ),
        },
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except BenchmarkError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        raise SystemExit(2)
