#!/usr/bin/env python3
"""Generate read-only SOURCE_ANCHOR_MANIFEST.json for Track S260 / EXP-Q128."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

EXPEDITION = Path.home() / "Projects" / "expedition"
SURVEY = json.loads((EXPEDITION / "scratch" / "q128_source_survey.json").read_text(encoding="utf-8"))
OUT = EXPEDITION / "track-s260-trigcreal-unconditional-upgrade" / "SOURCE_ANCHOR_MANIFEST.json"


def main() -> None:
    manifest = {
        "schema": "aletheia_s260_source_anchor_manifest_v1",
        "track": "Track S260",
        "experiment_id": "EXP-Q128",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "read_only_policy": "NEVER mutate any file listed below; verify exact on-disk SHA-256 in every arm --check run.",
        "summary_totals_s243_s244_s249": SURVEY["totals_s243_s244_s249"],
        "tracks": {},
    }
    for label, tr in SURVEY["tracks"].items():
        manifest["tracks"][label] = {
            "rel_root": tr["rel_root"],
            "lean_file_count": tr["lean_file_count"],
            "non_verify_lean_files": tr["non_verify_lean_files"],
            "total_lines": tr["total_lines"],
            "theorem_plus_lemma": tr["theorem_plus_lemma"],
            "def_plus_abbrev": tr["def_plus_abbrev"],
            "all_decls": tr["all_decls"],
            "verify_axioms_prints": tr["verify_axioms_prints"],
            "files": [
                {
                    "rel_path": fe["rel_path"],
                    "sha256": fe["sha256"],
                    "lines": fe["lines"],
                    "bytes": fe["bytes"],
                    "counts_by_kind": fe["counts_by_kind"],
                    "print_axioms_count": fe["print_axioms_count"],
                }
                for fe in tr["files"]
            ],
        }
    raw = json.dumps(manifest, indent=2, sort_keys=False) + "\n"
    OUT.write_text(raw, encoding="utf-8")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"Wrote {OUT.relative_to(EXPEDITION)} ({len(raw)} B) sha256={digest}")


if __name__ == "__main__":
    main()
