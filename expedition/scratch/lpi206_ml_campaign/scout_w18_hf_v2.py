#!/usr/bin/env python3
"""W18-HF-BLUEPRINT-V2 read-only scout: live HF metadata for the 3080 + M1 Max lineup.

Mutates nothing: only HfApi list_models / model_info / list_repo_tree and tiny
config.json reads. No weights are downloaded. Output: w18_hf_v2_scout.json.
"""
import json
import re
import sys
import traceback

from huggingface_hub import HfApi, hf_hub_download

api = HfApi()
OUT = {}
CACHE = "/tmp/opencode/hf_meta_cache"


def safe(fn, *a, **kw):
    try:
        return fn(*a, **kw)
    except Exception as e:  # noqa: BLE001 - scout keeps going on per-query failures
        return {"__error__": f"{type(e).__name__}: {str(e)[:300]}"}


def brief(m):
    keep = ("id", "downloads", "likes", "library_name", "pipeline_tag",
            "createdAt", "lastModified", "gated", "private", "tags")
    out = {}
    for k in keep:
        v = getattr(m, k, None)
        if v is not None:
            out[k] = str(v) if k in ("createdAt", "lastModified") else v
    tags = out.get("tags") or []
    out["tags_short"] = [t for t in tags if not t.startswith("base_model:") or any(
        s in t for s in ("mistral", "qwen", "gemma", "inkling"))]
    return out


def info(repo_id, files=True):
    m = safe(api.model_info, repo_id, files_metadata=files)
    if isinstance(m, dict):
        return m
    card = getattr(m, "cardData", None) or getattr(m, "card_data", None) or {}
    d = {
        "id": m.id,
        "downloads": getattr(m, "downloads", None),
        "likes": getattr(m, "likes", None),
        "license": card.get("license") if isinstance(card, dict) else None,
        "tags": getattr(m, "tags", None),
        "safetensors": getattr(m, "safetensors", None),
        "createdAt": str(getattr(m, "created_at", None) or getattr(m, "createdAt", None)),
        "lastModified": str(getattr(m, "last_modified", None) or getattr(m, "lastModified", None)),
        "gated": getattr(m, "gated", None),
        "library_name": getattr(m, "library_name", None),
    }
    sibs_raw = getattr(m, "siblings", None)
    if files and sibs_raw:
        sibs = [{"f": s.rfilename, "b": getattr(s, "size", None)} for s in sibs_raw]
        d["files"] = sibs
        d["total_bytes"] = sum(s["b"] or 0 for s in sibs)
        d["file_count"] = len(sibs)
    return d


def config(repo_id):
    for name in ("config.json",):
        p = safe(hf_hub_download, repo_id, name, cache_dir=CACHE)
        if isinstance(p, dict):
            continue
        try:
            with open(p) as f:
                return json.load(f)
        except Exception:  # noqa: BLE001
            continue
    return {"__error__": "no config.json"}


def family(tag, queries, authors=None):
    found = {}
    for q in queries:
        for m in safe(api.list_models, search=q, limit=100, sort="downloads") or []:
            if isinstance(m, dict):
                continue
            if m.author and authors and m.author not in authors:
                continue
            found[m.id] = brief(m)
    OUT[tag] = found
    return found


print("== families ==", file=sys.stderr)
family("gemma4", ["gemma-4"], authors={"google"})
family("inkling2mini", ["inkling-2-mini"])
family("mistral5nano", ["mistral-5-nano", "Mistral-5", "mistral-nano"])
family("qwen4_moe", ["qwen4-35b", "Qwen4-35B-A3B"])
family("devstral", ["devstral-small-2"])

for k, v in OUT.items():
    if isinstance(v, dict):
        print(k, len(v), list(v)[:25], file=sys.stderr)

print("== details ==", file=sys.stderr)
DETAIL_IDS = []
for tag in ("gemma4", "inkling2mini", "mistral5nano", "qwen4_moe", "devstral"):
    for mid in (OUT.get(tag) or {}):
        low = mid.lower()
        if tag == "gemma4" and not re.search(r"gemma-4-(e2b|e4b|26b-a4b|31b)", low):
            continue
        if tag == "mistral5nano" and "nano" not in low:
            continue
        DETAIL_IDS.append(mid)

OUT["details"] = {}
for mid in sorted(set(DETAIL_IDS)):
    print("  ", mid, file=sys.stderr)
    OUT["details"][mid] = info(mid)

# config.json only for the plausible base checkpoints (tiny file, no weights)
OUT["configs"] = {}
for mid in sorted(set(DETAIL_IDS)):
    if re.search(r"(base|-it$|instruct|mini$|nano$|A4B|31B|E2B|E4B|35B)", mid):
        OUT["configs"][mid] = config(mid)

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_hf_v2_scout.json", "w") as f:
    json.dump(OUT, f, indent=1, default=str)
print("WROTE w18_hf_v2_scout.json", file=sys.stderr)
