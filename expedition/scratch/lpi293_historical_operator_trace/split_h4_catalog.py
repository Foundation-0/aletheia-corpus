#!/usr/bin/env python3
"""Create a 100% H4-clean pure-math catalog (all 59 historical ops + 13 pure-math frontier classes) for Opus 5.6."""
import hashlib
import json
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace")
SRC = BASE / "HISTORICAL_OPERATOR_CATALOG.json"
DST = BASE / "HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json"

EXCLUDED_MODERN_IDS = {
    "shift_harmonic_ha",
    "hadamard_rotation",
    "so3_gram_nedo",
    "sgq4_p537",
    "baremetal_cpp_diffusion",
}

SCRUB_SUBSTRINGS = (
    "siliquant", "quantiz", "neural", "diffusion", "sgq4", "p537",
    "lora", "transformer", "softmax", "relu", "swiglu", "llm",
    "inference", "post-training", "nedo", "bare-metal c++",
)

def contains_ml(text: str) -> list[str]:
    low = text.lower()
    return [tok for tok in SCRUB_SUBSTRINGS if tok in low]

def main() -> None:
    data = json.loads(SRC.read_text(encoding="utf-8"))
    hist_list = data["historical_operators"]
    mod_list = data["modern_frontier_classes"]

    hist_clean = []
    hist_ml_hits = []
    for item in hist_list:
        hits = contains_ml(json.dumps(item, ensure_ascii=False))
        if hits:
            hist_ml_hits.append((item.get("id"), hits))
        else:
            hist_clean.append(item)

    mod_clean = []
    mod_excluded = []
    for item in mod_list:
        item_id = item.get("id", "")
        hits = contains_ml(json.dumps(item, ensure_ascii=False))
        if item_id in EXCLUDED_MODERN_IDS or hits:
            mod_excluded.append((item_id, hits))
        else:
            mod_clean.append(item)

    out = {
        "schema": data.get("schema", "lpi293.historical_operator_catalog.v1"),
        "scope": "pure_mathematics_and_classical_science_only",
        "feature_vocabulary": data["feature_vocabulary"],
        "historical_operators": hist_clean,
        "modern_frontier_classes": mod_clean,
    }
    raw = json.dumps(out, indent=2, ensure_ascii=False) + "\n"
    leak_check = contains_ml(raw)
    if leak_check:
        raise SystemExit(f"H4_LEAK_DETECTED: {leak_check}")
    DST.write_text(raw, encoding="utf-8")
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    print(f"hist: total={len(hist_list)} clean={len(hist_clean)} ml_excluded={hist_ml_hits}")
    print(f"modern: total={len(mod_list)} clean={len(mod_clean)} excluded={[x[0] for x in mod_excluded]}")
    print(f"modern_clean_ids={[x['id'] for x in mod_clean]}")
    print(f"h4_leak_check=CLEAN bytes={len(raw)} sha256={sha}")

if __name__ == "__main__":
    main()
