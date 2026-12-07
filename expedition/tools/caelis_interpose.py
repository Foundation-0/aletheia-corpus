#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Live Aletheia Law-5 Cross-Domain Operator Interposition CLI (`Caelis-v1`).

Integrates the Caelis 3-body Cayley triangle hyperspherical architecture directly
into Aletheia's Law-5 workflow over `cartography/epistemic_rag.sqlite` and
`OPERATOR_CARD_V1` JSON cards, with optional Hugging Face checkpoint loading
via `CaelisModel.from_pretrained("ahrazzle/caelis-v1")` (or local directory).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Optional

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
CAELIS_STUDY_DIR = EXPEDITION_ROOT / "studies" / "caelis-v1"
DEFAULT_RAG_DB = EXPEDITION_ROOT / "cartography" / "epistemic_rag.sqlite"

if str(CAELIS_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(CAELIS_STUDY_DIR))

from caelis.caelis_interpose import (  # noqa: E402
    OperatorTriad,
    build_canonical_cross_domain_pairs,
    caelis_isomorphism_score,
    compute_caelis_signature,
    euclidean_cosine_baseline,
    load_epistemic_rag_triads,
    operator_card_v1_to_triad,
    query_epistemic_rag,
    run_cross_domain_ablation,
    triad_to_vectors,
)


def _load_optional_model(model_id: Optional[str], use_fresh_neural: bool) -> Any:
    if model_id:
        from caelis.modeling_caelis import CaelisModel

        return CaelisModel.from_pretrained(model_id)
    if use_fresh_neural:
        import torch
        from caelis.configuration_caelis import CaelisConfig
        from caelis.modeling_caelis import CaelisModel

        torch.manual_seed(202612)
        return CaelisModel(CaelisConfig(d_model=64, d_edge=32, n_layers=2, n_heads=4, d_ff=128))
    return None


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Caelis Law-5 gauge-invariant 3-body Cayley triangle operator interposition tool."
    )
    parser.add_argument("--db", type=Path, default=DEFAULT_RAG_DB, help="Path to epistemic_rag.sqlite")
    parser.add_argument("--model-id", type=str, default=None, help="Local dir or HF repo (e.g. ahrazzle/caelis-v1)")
    parser.add_argument("--with-neural", action="store_true", help="Attach deterministic CaelisModel encoder")
    parser.add_argument("--benchmark", action="store_true", help="Run cross-domain SO(d) invariance ablation vs cosine")
    parser.add_argument("--query-card", type=Path, default=None, help="Path to an OPERATOR_CARD_V1 JSON file")
    parser.add_argument("--query-text", type=str, default=None, help="Domain-stripped query text to interpose")
    parser.add_argument("--query-lock", type=str, default="", help="Optional lock/obstruction facet text")
    parser.add_argument("--query-invariant", type=str, default="", help="Optional invariant/guarantee facet text")
    parser.add_argument("--top-k", type=int, default=8, help="Number of top RAG matches to return")
    args = parser.parse_args(argv)

    model = _load_optional_model(args.model_id, args.with_neural)
    payload: dict[str, Any] = {
        "tool": "caelis_interpose",
        "model_loaded": args.model_id if args.model_id else ("local_deterministic" if args.with_neural else "geometric_exact"),
    }

    if args.benchmark:
        payload["cross_domain_ablation"] = run_cross_domain_ablation(model=model)

    if args.query_card is not None:
        raw_card = json.loads(args.query_card.read_text(encoding="utf-8"))
        triad = operator_card_v1_to_triad(raw_card)
        payload["query_card_id"] = triad.card_id
        payload["rag_matches"] = query_epistemic_rag(args.db, triad, model=model, top_k=args.top_k)
    elif args.query_text is not None:
        triad = OperatorTriad(
            card_id="query:cli",
            title="CLI Law-5 Query",
            domain="query",
            lock_text=args.query_lock or args.query_text,
            mechanism_text=args.query_text,
            invariant_text=args.query_invariant or args.query_text,
        )
        payload["rag_matches"] = query_epistemic_rag(args.db, triad, model=model, top_k=args.top_k)

    if not args.benchmark and args.query_card is None and args.query_text is None:
        # Default live demonstration: benchmark + live query against epistemic_rag.sqlite
        payload["cross_domain_ablation"] = run_cross_domain_ablation(model=model)
        if args.db.is_file():
            positives, _ = build_canonical_cross_domain_pairs()
            sample_triad = positives[0][0]
            payload["sample_rag_query"] = {
                "query_id": sample_triad.card_id,
                "query_title": sample_triad.title,
                "top_matches": query_epistemic_rag(args.db, sample_triad, model=model, top_k=args.top_k),
            }

    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
