#!/usr/bin/env python3
"""Read-only live Hugging Face Hub demand & frontier Pareto telemetry collector (LPI-18).

ZERO weight downloads, ZERO private token reads (token=False for strict public-only reads).
"""
from __future__ import annotations

import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from huggingface_hub import HfApi


EXPAND_MODEL = [
    "downloads",
    "downloadsAllTime",
    "likes",
    "createdAt",
    "lastModified",
    "tags",
    "cardData",
    "pipeline_tag",
    "private",
    "gated",
    "library_name",
    "trendingScore",
    "safetensors",
]

EXPAND_DATASET = [
    "downloads",
    "downloadsAllTime",
    "likes",
    "createdAt",
    "lastModified",
    "tags",
    "cardData",
    "private",
    "gated",
    "trendingScore",
]

EXPAND_SPACE = [
    "likes",
    "createdAt",
    "lastModified",
    "tags",
    "cardData",
    "private",
    "sdk",
    "runtime",
    "trendingScore",
]


def iso(val: Any) -> str | None:
    if val is None:
        return None
    if isinstance(val, datetime):
        return val.astimezone(timezone.utc).isoformat()
    return str(val)


def extract_base_model(tags: list[str] | None, card_data: Any) -> list[str]:
    bases: list[str] = []
    if tags:
        for t in tags:
            if t.startswith("base_model:"):
                b = t.split(":", 1)[1]
                # strip prefixes like quantized:, finetune:, adapter:
                if ":" in b:
                    b = b.split(":", 1)[1]
                if b not in bases:
                    bases.append(b)
    if card_data is not None:
        bm = None
        if isinstance(card_data, dict):
            bm = card_data.get("base_model")
        else:
            bm = getattr(card_data, "base_model", None)
        if isinstance(bm, str) and bm not in bases:
            bases.append(bm)
        elif isinstance(bm, list):
            for x in bm:
                if isinstance(x, str) and x not in bases:
                    bases.append(x)
    return bases


def extract_license(tags: list[str] | None, card_data: Any) -> str | None:
    if card_data is not None:
        lic = card_data.get("license") if isinstance(card_data, dict) else getattr(card_data, "license", None)
        if lic:
            return str(lic)
    if tags:
        for t in tags:
            if t.startswith("license:"):
                return t.split(":", 1)[1]
    return None


def extract_params(info: Any) -> int | None:
    st = getattr(info, "safetensors", None)
    if st is None:
        return None
    if isinstance(st, dict):
        tot = st.get("total")
        return int(tot) if isinstance(tot, (int, float)) else None
    tot = getattr(st, "total", None)
    return int(tot) if isinstance(tot, (int, float)) else None


def serialize_model(m: Any) -> dict[str, Any]:
    tags = list(getattr(m, "tags", None) or [])
    card_data = getattr(m, "card_data", None)
    return {
        "id": m.id,
        "author": getattr(m, "author", None) or (m.id.split("/")[0] if "/" in m.id else None),
        "downloads_30d": getattr(m, "downloads", None),
        "downloads_all_time": getattr(m, "downloads_all_time", None),
        "likes": getattr(m, "likes", None),
        "trending_score": getattr(m, "trending_score", None),
        "created_at": iso(getattr(m, "created_at", None)),
        "last_modified": iso(getattr(m, "last_modified", None)),
        "pipeline_tag": getattr(m, "pipeline_tag", None),
        "library_name": getattr(m, "library_name", None),
        "gated": getattr(m, "gated", None),
        "private": getattr(m, "private", None),
        "license": extract_license(tags, card_data),
        "base_models": extract_base_model(tags, card_data),
        "params_safetensors": extract_params(m),
        "tags": tags[:25],
    }


def serialize_dataset(d: Any) -> dict[str, Any]:
    tags = list(getattr(d, "tags", None) or [])
    card_data = getattr(d, "card_data", None)
    return {
        "id": d.id,
        "downloads_30d": getattr(d, "downloads", None),
        "downloads_all_time": getattr(d, "downloads_all_time", None),
        "likes": getattr(d, "likes", None),
        "trending_score": getattr(d, "trending_score", None),
        "created_at": iso(getattr(d, "created_at", None)),
        "last_modified": iso(getattr(d, "last_modified", None)),
        "gated": getattr(d, "gated", None),
        "private": getattr(d, "private", None),
        "license": extract_license(tags, card_data),
        "tags": tags[:25],
    }


def serialize_space(s: Any) -> dict[str, Any]:
    tags = list(getattr(s, "tags", None) or [])
    runtime = getattr(s, "runtime", None)
    stage = getattr(runtime, "stage", None) if runtime is not None else None
    return {
        "id": s.id,
        "likes": getattr(s, "likes", None),
        "trending_score": getattr(s, "trending_score", None),
        "created_at": iso(getattr(s, "created_at", None)),
        "last_modified": iso(getattr(s, "last_modified", None)),
        "sdk": getattr(s, "sdk", None),
        "stage": stage,
        "private": getattr(s, "private", None),
        "tags": tags[:25],
    }


def safe_list_models(api: HfApi, **kwargs: Any) -> list[dict[str, Any]]:
    try:
        items = list(api.list_models(expand=EXPAND_MODEL, token=False, **kwargs))
        return [serialize_model(m) for m in items if not getattr(m, "private", False)]
    except Exception as exc:
        print(f"WARN list_models({kwargs}) failed: {exc}", file=sys.stderr)
        return []


def main() -> int:
    api = HfApi(token=False)
    ts_utc = datetime.now(timezone.utc).isoformat()

    # 1. All public ahrazzle models, datasets, spaces
    ahrazzle_models = safe_list_models(api, author="ahrazzle", sort="downloads", limit=200)
    ahrazzle_datasets = []
    try:
        ds = list(api.list_datasets(author="ahrazzle", expand=EXPAND_DATASET, sort="downloads", limit=200, token=False))
        ahrazzle_datasets = [serialize_dataset(d) for d in ds if not getattr(d, "private", False)]
    except Exception as exc:
        print(f"WARN ahrazzle datasets failed: {exc}", file=sys.stderr)

    ahrazzle_spaces = []
    try:
        sp = list(api.list_spaces(author="ahrazzle", expand=EXPAND_SPACE, sort="likes", limit=200, token=False))
        ahrazzle_spaces = [serialize_space(s) for s in sp if not getattr(s, "private", False)]
    except Exception as exc:
        print(f"WARN ahrazzle spaces failed: {exc}", file=sys.stderr)

    # 2. Global trending & top downloads on HF Hub (text-generation + overall)
    trending_all = safe_list_models(api, sort="trending_score", limit=80)
    trending_textgen = safe_list_models(api, pipeline_tag="text-generation", sort="trending_score", limit=80)
    top_downloads_textgen = safe_list_models(api, pipeline_tag="text-generation", sort="downloads", limit=80)

    # 3. Targeted 2025/2026 frontier families (official orgs + search)
    family_queries = [
        ("google_gemma", {"author": "google", "search": "gemma", "sort": "downloads", "limit": 30}),
        ("google_gemma_trending", {"author": "google", "search": "gemma", "sort": "trending_score", "limit": 25}),
        ("qwen_downloads", {"author": "Qwen", "sort": "downloads", "limit": 40}),
        ("qwen_trending", {"author": "Qwen", "sort": "trending_score", "limit": 40}),
        ("deepseek_downloads", {"author": "deepseek-ai", "sort": "downloads", "limit": 25}),
        ("deepseek_trending", {"author": "deepseek-ai", "sort": "trending_score", "limit": 25}),
        ("glm_zai", {"author": "zai-org", "sort": "downloads", "limit": 25}),
        ("glm_thudm", {"author": "THUDM", "sort": "downloads", "limit": 20}),
        ("meta_llama", {"author": "meta-llama", "sort": "downloads", "limit": 25}),
        ("meta_llama_trending", {"author": "meta-llama", "sort": "trending_score", "limit": 20}),
        ("mistral_downloads", {"author": "mistralai", "sort": "downloads", "limit": 30}),
        ("mistral_trending", {"author": "mistralai", "sort": "trending_score", "limit": 25}),
        ("microsoft_phi", {"author": "microsoft", "search": "phi", "sort": "downloads", "limit": 25}),
        ("nvidia_nemotron", {"author": "nvidia", "search": "Nemotron", "sort": "downloads", "limit": 30}),
        ("nvidia_nemotron_trending", {"author": "nvidia", "search": "Nemotron", "sort": "trending_score", "limit": 25}),
        ("openai_gpt_oss", {"author": "openai", "search": "gpt-oss", "sort": "downloads", "limit": 20}),
        ("muse_search", {"search": "Muse", "pipeline_tag": "text-generation", "sort": "trending_score", "limit": 25}),
        ("muse_glimmer", {"search": "Glimmer", "sort": "downloads", "limit": 20}),
        ("inkling_search", {"search": "inkling", "sort": "downloads", "limit": 20}),
        ("thinkingmachines", {"author": "thinkingmachines", "sort": "downloads", "limit": 20}),
        ("moonshot_kimi", {"author": "moonshotai", "sort": "downloads", "limit": 20}),
        ("minimax", {"author": "MiniMaxAI", "sort": "downloads", "limit": 20}),
        ("xiaomi_mimo", {"author": "XiaomiMiMo", "sort": "downloads", "limit": 20}),
        ("stepfun", {"author": "stepfun-ai", "sort": "downloads", "limit": 20}),
        ("allenai_olmo", {"author": "allenai", "sort": "trending_score", "limit": 20}),
        ("unsloth_trending", {"author": "unsloth", "sort": "trending_score", "limit": 30}),
        ("bartowski_trending", {"author": "bartowski", "sort": "trending_score", "limit": 25}),
    ]

    families: dict[str, list[dict[str, Any]]] = {}
    for key, kw in family_queries:
        families[key] = safe_list_models(api, **kw)

    # Also check specific HALO / frontier candidate repos directly if missed
    direct_candidates = [
        "Qwen/Qwen4-35B-A3B",
        "Qwen/Qwen4-35B-A3B-Instruct",
        "Qwen/Qwen3.5-9B",
        "Qwen/Qwen3.5-27B",
        "Qwen/Qwen3.5-35B-A3B",
        "google/gemma-4-31B-it",
        "google/gemma-4-26B-A4B-it",
        "google/gemma-4-E4B-it",
        "google/gemma-4-E2B-it",
        "google/gemma-3-12b-it",
        "google/gemma-3-27b-it",
        "google/gemma-3-4b-it",
        "openai/gpt-oss-20b",
        "openai/gpt-oss-120b",
        "meta-llama/Llama-4-Scout-17B-16E-Instruct",
        "meta-llama/Llama-4-Maverick-17B-128E-Instruct",
        "deepseek-ai/DeepSeek-V4",
        "deepseek-ai/DeepSeek-V3.2",
        "zai-org/GLM-5",
        "zai-org/GLM-4.7-Flash",
        "nvidia/NVIDIA-Nemotron-3-Nano-30B-A3B-BF16",
        "nvidia/Nemotron-Cascade-2-30B-A3B",
        "mistralai/Mistral-Small-3.2-24B-Instruct-2506",
        "microsoft/phi-4",
    ]
    direct_results: dict[str, Any] = {}
    for repo_id in direct_candidates:
        try:
            info = api.model_info(repo_id, expand=EXPAND_MODEL, token=False)
            if not getattr(info, "private", False):
                direct_results[repo_id] = serialize_model(info)
        except Exception:
            pass

    payload = {
        "collected_at_utc": ts_utc,
        "ahrazzle": {
            "models": ahrazzle_models,
            "datasets": ahrazzle_datasets,
            "spaces": ahrazzle_spaces,
        },
        "global": {
            "trending_all": trending_all,
            "trending_textgen": trending_textgen,
            "top_downloads_textgen": top_downloads_textgen,
        },
        "families": families,
        "direct_candidates": direct_results,
    }

    out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hf_pareto_telemetry_dec10.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True), encoding="utf-8")

    # Compact console summary
    print(f"COLLECTED_AT={ts_utc}")
    print(
        f"AHRAZZLE: models={len(ahrazzle_models)} datasets={len(ahrazzle_datasets)} spaces={len(ahrazzle_spaces)}"
    )
    print("\n=== AHRAZZLE MODELS (by 30d downloads) ===")
    for m in sorted(ahrazzle_models, key=lambda x: (x["downloads_30d"] or 0, x["downloads_all_time"] or 0), reverse=True):
        print(
            f"  {m['id']}: 30d={m['downloads_30d']} all={m['downloads_all_time']} likes={m['likes']} "
            f"trend={m['trending_score']} base={m['base_models']} created={str(m['created_at'])[:10]}"
        )
    print("\n=== AHRAZZLE DATASETS ===")
    for d in sorted(ahrazzle_datasets, key=lambda x: (x["downloads_30d"] or 0, x["downloads_all_time"] or 0), reverse=True):
        print(
            f"  {d['id']}: 30d={d['downloads_30d']} all={d['downloads_all_time']} likes={d['likes']} "
            f"created={str(d['created_at'])[:10]}"
        )
    print("\n=== AHRAZZLE SPACES ===")
    for s in sorted(ahrazzle_spaces, key=lambda x: (x["likes"] or 0), reverse=True):
        print(f"  {s['id']}: likes={s['likes']} sdk={s['sdk']} stage={s['stage']} created={str(s['created_at'])[:10]}")

    print("\n=== TOP 20 TRENDING TEXT-GEN ===")
    for m in trending_textgen[:20]:
        print(
            f"  {m['id']}: 30d={m['downloads_30d']} all={m['downloads_all_time']} likes={m['likes']} "
            f"trend={m['trending_score']} params={m['params_safetensors']} lic={m['license']} created={str(m['created_at'])[:10]}"
        )
    print("\n=== DIRECT CANDIDATES FOUND ===")
    for k, m in sorted(direct_results.items(), key=lambda kv: (kv[1]["downloads_30d"] or 0), reverse=True):
        print(
            f"  {k}: 30d={m['downloads_30d']} all={m['downloads_all_time']} likes={m['likes']} "
            f"trend={m['trending_score']} params={m['params_safetensors']} lic={m['license']} created={str(m['created_at'])[:10]}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
