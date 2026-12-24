#!/usr/bin/env python3
"""Live Aletheia / Kaizen CLI Wrapper for Foundation-0/braid (`LPI-27`).

Bridges the standalone modular `Foundation-0/braid` cyclic hypergraph, exact-Q
Borromean Lock x Key solver, Hodge 1-Laplacian harmonic hole detector, and
Cayley-Menger 3-body resonance engine directly into `expedition/tools/` for
`portal_ingest_interpose.py` and `@kaizen-core` (`SOP-21`).

Strictly enforces `WC_PRIV=0` isolation across live workspace/SQLite/portal
ingestion, zero bare asserts, and 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
PROJECTS_ROOT = EXPEDITION_ROOT.parent
BRAID_REPO_DIR = PROJECTS_ROOT / "braid"
DEFAULT_SQLITE = EXPEDITION_ROOT / "cartography" / "epistemic_rag.sqlite"
DEFAULT_PORTALS = EXPEDITION_ROOT / "cartography" / "frontier_portals.md"

if str(BRAID_REPO_DIR) not in sys.path:
    sys.path.insert(0, str(BRAID_REPO_DIR))

from braid.cli import run_discover  # noqa: E402
from braid.hypergraph import BraidEngine  # noqa: E402
from braid.ingestor import (  # noqa: E402
    build_public_portfolio_corpus,
    extract_bare_primitives,
    extract_surface_tokens,
    ingest_local_workspace,
)
from braid.schema import (  # noqa: E402
    OperatorCard,
    parse_fraction,
    require_public_clean,
)


LOCAL_EXCLUDED_REPOS: tuple[str, ...] = (
    "halo",
    "halo-private",
    "wc-opti",
    "wc-spec",
    "wc-showcase",
    "aletheia-corpus",
    "gemma-4-31b-it-orthtriad-lora-wave2",
    "hone-c11-port",
    "silikernels-port",
    "siliquant-port",
    "weft-c11-port",
)

LOCAL_PRIVACY_PATTERNS: tuple[str, ...] = (
    r"\bahrazzle/halo(?:-private)?\b",
    r"\bhalo[-_]?private\b",
    r"\bwhite\s*circle\b",
    r"\bwhitecircle\b",
    r"\bwc[-_]?opti\b",
    r"\bwc[-_]?spec\b",
    r"\bwc[-_]?showcase\b",
    r"\borthtriad\b",
    r"\bgemma-4-31b-it-orthtriad\b",
    r"\bmuse[-_]?glimmer\b",
    r"\bchabi[/\\]",
    r"\baletheia[-_]corpus\b",
)


def _parse_channel_kv(items: Sequence[str]) -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for raw in items:
        if "=" not in raw:
            raise ValueError(f"Expected channel=p/q specification, got {raw!r}")
        ch, val = raw.split("=", 1)
        out[ch.strip()] = parse_fraction(val.strip())
    return out


def query_braid_interpose(
    query_text: str,
    locks: Sequence[str] = (),
    keys: Sequence[str] = (),
    carrier: str = "spectral_manifold",
    include_live_workspace: bool = True,
    top_k: int = 8,
    version: str = "v0.2",
) -> dict[str, Any]:
    """Run domain-stripped cyclic/Borromean interposition for a live Turn-0 or Kaizen query."""
    require_public_clean(query_text, context="braid_converge.query_text", extra_patterns=LOCAL_PRIVACY_PATTERNS)
    cards, _, filled_tris = build_public_portfolio_corpus()
    ingest_summary: dict[str, Any] = {"live_workspace": False, "wc_priv_leaks": 0}
    if include_live_workspace:
        rep = ingest_local_workspace(
            projects_dir=PROJECTS_ROOT,
            sqlite_path=DEFAULT_SQLITE if DEFAULT_SQLITE.is_file() else None,
            portals_path=DEFAULT_PORTALS if DEFAULT_PORTALS.is_file() else None,
            max_sqlite_nodes=40,
            max_portals=15,
            extra_excluded_repos=LOCAL_EXCLUDED_REPOS,
            extra_exclude_patterns=LOCAL_PRIVACY_PATTERNS,
        )
        seen = {c.id for c in cards}
        cards = list(cards) + [c for c in rep.cards if c.id not in seen]
        ingest_summary = {
            "live_workspace": True,
            "scanned_repos": rep.scanned_repos,
            "skipped_private_repos": rep.skipped_private_repos,
            "sqlite_excluded_private": rep.sqlite_rows_excluded_private,
            "portals_excluded_private": rep.portals_excluded_private,
            "wc_priv_leaks": rep.final_leak_count,
        }

    obs = _parse_channel_kv(locks)
    cans = _parse_channel_kv(keys)
    ctypes = {ch: carrier for ch in (set(obs.keys()) | set(cans.keys()))}
    prims = extract_bare_primitives(query_text) or ("general_query_operator",)
    lex = extract_surface_tokens(query_text, limit=16)

    q_card = OperatorCard(
        id="query:live_interpose",
        repo="Foundation-0/braid-query",
        org="Foundation-0",
        pillar="pure_math_formal",
        title="Live Braid Interposition Query",
        timestamp_order=999999,
        bare_primitives=prims,
        invariants=("live_query",),
        scaling_law="interposed",
        obstructions=obs,
        cancellations=cans,
        channel_types=ctypes,
        provenance_sha=hashlib.sha256(query_text.encode("utf-8")).hexdigest()[:16],
        status="GAP" if obs else "PARTIAL",
        lexical_terms=lex,
    )
    engine = BraidEngine(version=version)
    matches = engine.rank_candidates_for_query(
        q_card,
        cards,
        known_filled_triangles=filled_tris,
        top_k=top_k,
    )
    return {
        "schema": "aletheia.braid_converge.interpose.v1",
        "version": version,
        "query_primitives": list(prims),
        "ingest_summary": ingest_summary,
        "pool_cards": len(cards),
        "top_matches": matches,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Aletheia / Kaizen CLI wrapper for Foundation-0/braid convergence engine."
    )
    parser.add_argument("--version", choices=("v0.1", "v0.2"), default="v0.2")
    parser.add_argument("--top-k", type=int, default=10)
    parser.add_argument("--query-text", type=str, default=None, help="Domain-stripped text for Turn-0 interposition")
    parser.add_argument("--lock", action="append", default=[], help="Typed obstruction channel=p/q (repeatable)")
    parser.add_argument("--key", action="append", default=[], help="Typed cancellation channel=p/q (repeatable)")
    parser.add_argument("--carrier", type=str, default="spectral_manifold")
    parser.add_argument("--snapshot-only", action="store_true", help="Skip live workspace scan and use public snapshot only")
    args = parser.parse_args(argv)

    if args.query_text is not None:
        payload = query_braid_interpose(
            query_text=args.query_text,
            locks=args.lock,
            keys=args.key,
            carrier=args.carrier,
            include_live_workspace=(not args.snapshot_only),
            top_k=args.top_k,
            version=args.version,
        )
    else:
        payload = run_discover(
            version=args.version,
            top_k=args.top_k,
            projects_dir=None if args.snapshot_only else PROJECTS_ROOT,
            sqlite_path=None if args.snapshot_only else (DEFAULT_SQLITE if DEFAULT_SQLITE.is_file() else None),
            portals_path=None if args.snapshot_only else (DEFAULT_PORTALS if DEFAULT_PORTALS.is_file() else None),
            extra_excluded_repos=LOCAL_EXCLUDED_REPOS,
            extra_exclude_patterns=LOCAL_PRIVACY_PATTERNS,
        )
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
