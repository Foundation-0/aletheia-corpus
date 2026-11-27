#!/usr/bin/env python3
"""Turn-0 Domain-Stripped Full-Portfolio Portal Interposition Gate (SOP-19 / CS-28).

Strips disciplinary labels into coordinate-/domain-free mathematical primitives
(Law 5 Stage A), queries the full 880-node persistent `epistemic_rag.sqlite`
archive across ALL prior tracks/portals/datasets, and scores EVERY orthogonal
active research/engineering pillar so cross-domain collisions (e.g., convex
covering -> SiliQuant quantization; BP/carving -> MaleCNS connectome) surface
automatically at Turn 0 without manual PI prompting.

Stdlib-only, zero bare asserts, safe under `python3 -I -B / -I -O -B / -I -B -W error`.
"""
from __future__ import annotations

import argparse
import json
import re
import sqlite3
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
RAG_TOOL = EXPEDITION_ROOT / "tools" / "epistemic_rag_graph.py"
RAG_DB = EXPEDITION_ROOT / "cartography" / "epistemic_rag.sqlite"

# Canonical archive retrieval anchor terms per pillar (queried live against epistemic_rag.sqlite).
PILLAR_ARCHIVE_ANCHORS: dict[str, tuple[str, ...]] = {
    "optimization_quantization": ("siliquant", "blockh4", "weft", "quadlpt", "quantization", "codebook"),
    "architecture_silicon": ("holosphere", "silikernels", "fwht", "monarch", "cayley", "sm_86", "holoemit"),
    "pure_math_formal": ("math0", "quotient-lp-bounds", "incentre-lattices", "point-charges", "track-s105", "track-s161"),
    "bio_connectome": ("malecns", "track-s102", "drosophila", "connectome", "biosignal", "track-s162"),
    "physical_engineering": ("optifab", "point-charges", "gravity", "truss", "thermal"),
    "verification_swarm": ("Foundation-0/aletheia", "audit-check", "mutate", "track-s160", "cs-26"),
    "historical_heritage": ("bayt-al-hikma", "al-kashi", "ibn al-nafis", "ibn sina", "al-tusi", "al-biruni"),
}

# Domain-stripped primitive clusters mapped to orthogonal active pillars.
# Each entry: (pillar_id, pillar_label, repos_and_tracks, primitive_patterns)
PILLAR_SPECS: tuple[tuple[str, str, str, tuple[tuple[str, str], ...]], ...] = (
    (
        "optimization_quantization",
        "Optimization & Quantization (SiliQuant / Weft)",
        "Moissanite-Labs/siliquant, Moissanite-Labs/weft, Track S20b/S73/S86/S163",
        (
            ("convex_covering_packing", r"\b(cover(?:ing|ed)?|homothet(?:ic|s)?|pack(?:ing|ed)?|voronoi|lattice|codebook|quantiz\w*|covering\s+radius|metric\s+entropy)\b"),
            ("ellipsoid_affine_whitening", r"\b(john(?:'s)?\s+(?:position|ellipsoid)|l[oö]wner|ellipsoid|whiten\w*|precondition\w*|mean\s+width|anisotrop\w*|difference\s+body|support\s+function|orthogon\w*\s+cube)\b"),
            ("minimax_lp_chebyshev", r"\b(helly|chebyshev|minimax|l_?inf|linear\s+program|farkas|dual\s+cut|convex\s+hull|polytop\w*)\b"),
            ("discrete_sign_pruning_mask", r"\b(prun\w*|carv\w*|spars\w*|sign[- ]?flip|ternary|mask\w*|bit[- ]?pack\w*|rollback|low[- ]?rank|outlier)\b"),
        ),
    ),
    (
        "architecture_silicon",
        "Architecture & Silicon (HoloSphere / SiliKernels / HoloEmit / SiliSense)",
        "Moissanite-Labs/holosphere, Moissanite-Labs/silikernels, Moissanite-Labs/holoemit, Moissanite-Labs/silisense",
        (
            ("fast_transform_fourier_hadamard", r"\b(fourier|hadamard|fwht|walsh|monarch|butterfly|spectral|convolution|kernel)\b"),
            ("recurrent_loop_state_transport", r"\b(loop(?:ed|s|ing)?|recurren\w*|state[- ]?space|holonomy|cayley|su\(2\)|woodbury|fixed[- ]?point|contraction|multi[- ]?token|speculative)\b"),
            ("hardware_memory_sparsity", r"\b(hbm|sram|smem|cache|roofline|bandwidth|spill|cuda|ptx|avx|bitmap|paging|fault|syndrome|secded|canary)\b"),
        ),
    ),
    (
        "pure_math_formal",
        "Pure Math & Formal Proofs (math0 / quotient-lp-bounds / point-charges / incentre-lattices)",
        "Foundation-0/math0, Foundation-0/quotient-lp-bounds, Foundation-0/point-charges, Foundation-0/incentre-lattices, Track S105/S161",
        (
            ("combinatorial_matroid_polytope", r"\b(matroid|kazhdan|lusztig|z[- ]?polynomial|log[- ]?concav\w*|chow|gabidulin|spread\s+pack\w*|cross[- ]?polytope|simplex|polytop\w*|cauchy\s+perimeter|shadow\s+boundary)\b"),
            ("spectral_inertia_duality", r"\b(krein|sylvester|inertia|schur\s+complement|hodge|harmonic|laplacian|ghost\s+parity|self[- ]?adjoint|mellin|zeta|divisor|sieve|fluctuation)\b"),
            ("formal_lean_certificate", r"\b(lean\s*4|mathlib|formal(?:iz\w*|ly\s+verified)|axiom|certificate|unconditional|rigidity)\b"),
        ),
    ),
    (
        "bio_connectome",
        "Biological & Connectome Systems (Track S102 MaleCNS Fly Brain / Track S20c Biosignals)",
        "Track S102 (166.7k-neuron Drosophila MaleCNS v1.0), Track S162, Track S20c, cave-expedition",
        (
            ("neural_belief_message_passing", r"\b(belief\s+propagation|prefrontal|cortex|planning|factor\s+graph|cavity|bethe|message\s+passing|damping|loopy)\b"),
            ("signed_connectome_topology", r"\b(connectome|neuron\w*|synap\w*|dale(?:'s)?|excitatory|inhibitory|frustrat\w*|reciprocity|triad|motif|topology|routing\s+graph|carv\w*)\b"),
            ("physiological_biosignal_dynamics", r"\b(ecg|cardiac|pulse|rhythmic|biosignal|liquid|continuous[- ]?time|lif|spik\w*|sensorimotor)\b"),
        ),
    ),
    (
        "physical_engineering",
        "Physical & Manufacturing Systems (OptiFab / Gravity / Mechanics)",
        "aska-physical/optifab, Foundation-0/point-charges, Track S153",
        (
            ("physical_mechanics_field", r"\b(gravity|gravimeter|channel\s+capacity|ostrogradsky|hamiltonian|symplectic|truss|thermal|aerospace|structural|equilibrium|electrostatic|fluid)\b"),
        ),
    ),
    (
        "verification_swarm",
        "Verification, Governance & Swarm Efficiency (Aletheia / CS-01..CS-28)",
        "Foundation-0/aletheia, Track S160, CS-08/CS-09/CS-12/CS-26/CS-27/CS-28",
        (
            ("eval_governance_efficiency", r"\b(perplexity|benchmark|compaction|context\s+window|cache|swarm|collusion|reciprocity|verifier|audit|harness|mutation|fail[- ]?closed|prior[- ]?tilt|backdoor)\b"),
        ),
    ),
    (
        "historical_heritage",
        "Historical & Foundational Corpora (Bayt al-Hikma / SOP-16)",
        "Foundation-0/bayt-al-hikma, Tracks S89-S92/S150/S162",
        (
            ("classical_exact_operators", r"\b(fixed[- ]?radix|al[- ]?kashi|al[- ]?tusi|ibn\s+al[- ]?nafis|ibn\s+sina|septal|cavity|pulse|rotational|divisor|sieve|recurrence|iterative\s+contraction|convex\s+geometry|polyhedr\w*)\b"),
        ),
    ),
)


def strip_and_score_pillars(text: str) -> list[dict[str, Any]]:
    lowered = text.lower()
    results: list[dict[str, Any]] = []
    for pid, label, repos, rules in PILLAR_SPECS:
        matched_primitives: list[dict[str, Any]] = []
        total_hits = 0
        for prim_name, pat in rules:
            found = sorted(set(m.group(0).strip() for m in re.finditer(pat, lowered)))
            if found:
                matched_primitives.append({"primitive": prim_name, "terms": found[:8], "count": len(found)})
                total_hits += len(found)
        results.append(
            {
                "pillar": pid,
                "label": label,
                "repos": repos,
                "hit": total_hits > 0,
                "score": total_hits,
                "matched_primitives": matched_primitives,
                "required_action": (
                    "AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION"
                    if total_hits > 0
                    else "CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE"
                ),
            }
        )
    results.sort(key=lambda r: (-r["score"], r["pillar"]))
    return results


def query_rag_interpose(title: str, text: str, top_k: int) -> dict[str, Any]:
    if not RAG_TOOL.is_file():
        return {"available": False, "error": f"missing {RAG_TOOL}"}
    cmd = [
        sys.executable,
        "-B",
        str(RAG_TOOL),
        "--interpose",
        "--title",
        title,
        "--text",
        text,
        "--verify-operators",
        "--top-k",
        str(top_k),
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=30)
    if proc.returncode != 0:
        return {"available": False, "rc": proc.returncode, "stderr": proc.stderr.strip()[:300]}
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return {"available": False, "error": f"json_decode: {exc}"}
    return {"available": True, "payload": parsed}


def query_pillar_archive_nodes(pillar_id: str, limit: int = 4) -> list[dict[str, Any]]:
    """Query the live persistent SQLite epistemic archive for prior tracks/repos/portals in a hit pillar."""
    if not RAG_DB.is_file():
        return []
    anchors = PILLAR_ARCHIVE_ANCHORS.get(pillar_id, ())
    if not anchors:
        return []
    con = sqlite3.connect(f"file:{RAG_DB}?mode=ro", uri=True)
    try:
        seen: set[str] = set()
        hits: list[dict[str, Any]] = []
        # Prefer tracks, repos, and portals over auxiliary artifacts for concise high-signal surfacing.
        priority = {"track": 0, "repo": 1, "portal": 2, "primary_treatise": 3, "hf_artifact": 4}
        candidates: list[tuple[int, str, str, str]] = []
        for kw in anchors:
            like = f"%{kw.lower()}%"
            rows = con.execute(
                "SELECT id, node_type, title FROM nodes "
                "WHERE lower(id) LIKE ? OR lower(title) LIKE ? OR lower(summary) LIKE ? "
                "LIMIT 12",
                (like, like, like),
            ).fetchall()
            for nid, ntype, title in rows:
                if nid not in seen:
                    seen.add(nid)
                    candidates.append((priority.get(ntype, 9), str(nid), str(ntype), str(title)))
        candidates.sort(key=lambda r: (r[0], r[1]))
        for _, nid, ntype, title in candidates[:limit]:
            hits.append({"node_id": nid, "kind": ntype, "title": title[:115]})
        return hits
    finally:
        con.close()


def _normalize_rag_item(h: dict[str, Any], bucket: str) -> dict[str, Any]:
    return {
        "bucket": bucket,
        "node_id": h.get("node_id") or h.get("id") or h.get("target_id"),
        "kind": h.get("kind") or h.get("node_type"),
        "title": str(h.get("title") or h.get("label") or "")[:110],
        "rrf_score_q": h.get("rrf_score_q") or h.get("score"),
        "ppr_score_q": h.get("ppr_score_q"),
        "gate_status": h.get("gate_status") or bucket,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Turn-0 Domain-Stripped Full-Portfolio Interposition (SOP-19 / CS-28)")
    ap.add_argument("--title", required=True, help="Incoming portal title")
    ap.add_argument("--text", default="", help="Inline abstract/mechanism text")
    ap.add_argument("--file", default="", help="Optional path to extracted portal text")
    ap.add_argument("--top-k", type=int, default=8, help="RAG hits to surface")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)

    body = args.text
    if args.file:
        p = Path(args.file)
        if not p.is_file():
            print(json.dumps({"error": f"file not found: {args.file}"}), file=sys.stderr)
            return 2
        body = (body + "\n" + p.read_text(encoding="utf-8", errors="replace")[:20000]).strip()
    if not body.strip():
        print(json.dumps({"error": "empty portal text"}), file=sys.stderr)
        return 2

    combined = f"{args.title}\n{body}"
    pillars = strip_and_score_pillars(combined)
    for row in pillars:
        if row["hit"]:
            row["archive_nodes"] = query_pillar_archive_nodes(row["pillar"], limit=4)
        else:
            row["archive_nodes"] = []
    rag = query_rag_interpose(args.title, body[:4000], args.top_k)

    # Extract concise RAG hits across all three schema buckets (verified hits, candidates, lexical leads).
    rag_hits: list[dict[str, Any]] = []
    if rag.get("available"):
        payload = rag["payload"]
        for bucket in ("hits", "candidates_needing_proof", "rejected_smuggles"):
            items = payload.get(bucket) or []
            for h in items:
                if isinstance(h, dict) and len(rag_hits) < args.top_k:
                    rag_hits.append(_normalize_rag_item(h, bucket))

    out = {
        "schema": "aletheia.turn0_interpose.v1",
        "law5_guard": "TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION",
        "title": args.title,
        "pillars_hit": sum(1 for r in pillars if r["hit"]),
        "pillars_total": len(pillars),
        "pillar_matrix": pillars,
        "rag_available": rag.get("available", False),
        "rag_hits": rag_hits,
    }

    if args.json:
        print(json.dumps(out, indent=2, sort_keys=True))
    else:
        print(f"=== TURN-0 FULL-PORTFOLIO INTERPOSITION (SOP-19 / CS-28): {args.title} ===")
        print(f"Pillars Hit: {out['pillars_hit']}/{out['pillars_total']}  [Law-5 Guard: candidates require exact-operator proof or obstruction]")
        for r in pillars:
            mark = "HIT " if r["hit"] else "miss"
            prims = ", ".join(f"{m['primitive']}({','.join(m['terms'][:3])})" for m in r["matched_primitives"])
            print(f"  [{mark}] ({r['score']:2d}) {r['label']} :: {prims or 'none -> confirm N/A'}")
            for an in r["archive_nodes"]:
                print(f"        -> archive [{an['kind']}] {an['node_id']}: {an['title']}")
        if rag_hits:
            print(f"--- Direct RAG Interpose Hits ({len(rag_hits)}) ---")
            for h in rag_hits:
                print(f"  - [{h['bucket']}|{h['kind']}] {h['node_id']}: {h['title']} (rrf={h['rrf_score_q']}, ppr={h['ppr_score_q']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
