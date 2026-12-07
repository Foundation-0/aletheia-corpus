#!/usr/bin/env python3
"""Extract exact angle/cosine families, conditional theorems, and S259 TrigCReal API."""
from __future__ import annotations

import json
import re
from pathlib import Path

EXPEDITION = Path.home() / "Projects" / "expedition"
SURVEY = json.loads((EXPEDITION / "scratch" / "q128_source_survey.json").read_text(encoding="utf-8"))


def summarize_track_decls(track_key: str, interesting_files: list[str] | None = None) -> None:
    print(f"\n================ {track_key} ================")
    tr = SURVEY["tracks"][track_key]
    for fe in tr["files"]:
        rel = fe["rel_path"]
        if rel.endswith("VerifyAxioms.lean") or rel.endswith("SchurSteklov.lean") or rel.endswith("LatticeIsotropy.lean") or rel.endswith("PiDichotomy.lean") or rel.endswith("TrigCReal.lean") or rel.endswith("ContinuumCore.lean"):
            continue
        if interesting_files and not any(rel.endswith(x) for x in interesting_files):
            continue
        print(f"\n--- {rel} (L={fe['lines']}, sha={fe['sha256']}) ---")
        # Show all theorem declarations (grouped or filtered if huge)
        thms = [d for d in fe["decls"] if d["kind"] in {"theorem", "lemma"}]
        defs = [d for d in fe["decls"] if d["kind"] in {"def", "abbrev", "structure", "inductive"}]
        print(f"  [defs/types: {len(defs)}] " + ", ".join(d["name"] for d in defs[:25]) + (" ..." if len(defs) > 25 else ""))
        print(f"  [theorems: {len(thms)}]")
        for d in thms:
            # Filter out tiny pure ring/field arithmetic helpers only for huge files
            nm = d["name"]
            if len(thms) > 65 and any(nm.startswith(p) for p in ("add_", "mul_", "sub_", "neg_", "zero_", "one_", "le_", "lt_", "eq_", "ofInt_", "toRat_", "norm_", "inv_")):
                continue
            print(f"    L{d['line']}: {d['qualified']} :: {d['sig'][:160]}")


def main() -> None:
    summarize_track_decls("S259_ArmC", ["ChebyshevNiven.lean", "TrigSeries.lean"])
    summarize_track_decls("S250", ["ContinuumBridge.lean", "SinEnclosure.lean"])
    summarize_track_decls("S243", ["AquariusA2.lean", "GaloisDescent.lean", "PolyIdentity.lean", "SteklovEnvelope.lean", "TaylorJet7A12.lean"])
    summarize_track_decls("S244", ["ChebyshevObstruction.lean", "V120Geometry.lean", "V720Covering.lean", "FourDesignIsotropy.lean"])
    summarize_track_decls("S249", ["ChebyshevObstruction.lean", "LeechDecoupling.lean", "Polytopes.lean", "RootSystems.lean", "UniversalTheorem.lean"])


if __name__ == "__main__":
    main()
