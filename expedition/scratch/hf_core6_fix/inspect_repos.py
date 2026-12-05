#!/usr/bin/env python3
"""Read-only metadata-only (WEIGHTS=0) inspection of the 6 private Core-8F HF repos and their upstream licenses."""
from __future__ import annotations

import json
from pathlib import Path
import urllib.error
import urllib.request
from huggingface_hub import HfApi, hf_hub_download

BASE_DIR = Path.home() / "Projects/expedition/scratch/hf_core6_fix"
CUR_DIR = BASE_DIR / "current_hf"
UP_DIR = BASE_DIR / "upstream_licenses"

TARGETS = [
    ("siligptoss_20b_v2", "ahrazzle/siligptoss-20b-v2", "openai/gpt-oss-20b", "6cee5e81ee83917806bbde320786a8fb61efebee"),
    ("silimistral_24b_v2", "ahrazzle/silimistral-24b-v2", "mistralai/Devstral-Small-2-24B-Instruct-2512", "d9ff3a2e073c5593f4d4fef4513eb067e862839f"),
    ("silinemotron35_30b_v2", "ahrazzle/silinemotron35-30b-v2", "nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16", "a9904d24bcc1d289a1950fa9d2b978c47cf903b9"),
    ("silimuse_30b_v2", "ahrazzle/silimuse-30b-v2", "meta-models/Muse-Glimmer-30B", "1297fd7dfeac4598948a5d15886968435c81c2b7"),
    ("siligemma4_31b_v2", "ahrazzle/siligemma4-31b-v2", "google/gemma-4-31B-it", "842da3794eaa0b77d5f08bae87a17459d91ff475"),
    ("siliqwen4_v2_b2pro", "ahrazzle/siliqwen4-v2-b2pro", "Qwen/Qwen4-35B-A3B", "849378c8db0d4537b7c6731738147378729d8920"),
]

BINARY_EXTS = {".slqw", ".slqi", ".slgb", ".slhs", ".safetensors", ".bin", ".pt", ".pth", ".gguf"}


def check_url(url: str) -> int:
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "Mozilla/5.0"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return int(r.status)
    except urllib.error.HTTPError as e:
        if e.code == 405:
            req2 = urllib.request.Request(url, method="GET", headers={"User-Agent": "Mozilla/5.0"})
            try:
                with urllib.request.urlopen(req2, timeout=15) as r2:
                    return int(r2.status)
            except urllib.error.HTTPError as e2:
                return int(e2.code)
        return int(e.code)
    except Exception:
        return -1


def main() -> None:
    api = HfApi()
    summary = {}
    for slug, repo_id, up_repo, up_sha in TARGETS:
        info = api.model_info(repo_id=repo_id)
        siblings = sorted(s.rfilename for s in (info.siblings or []))
        repo_dir = CUR_DIR / slug
        repo_dir.mkdir(parents=True, exist_ok=True)
        dl_files = []
        for fn in siblings:
            if any(fn.lower().endswith(ext) for ext in BINARY_EXTS):
                continue
            p = hf_hub_download(repo_id=repo_id, filename=fn, revision=info.sha)
            dest = repo_dir / fn
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(Path(p).read_bytes())
            dl_files.append(fn)

        # Inspect upstream repo files at pinned sha
        up_info = api.model_info(repo_id=up_repo, revision=up_sha)
        up_siblings = sorted(s.rfilename for s in (up_info.siblings or []))
        up_lic_files = [
            f for f in up_siblings
            if any(tok in f.lower() for tok in ("license", "notice", "terms", "copying", "readme"))
        ]
        up_slug_dir = UP_DIR / slug
        up_slug_dir.mkdir(parents=True, exist_ok=True)
        fetched_up = []
        for fn in up_lic_files:
            if fn.count("/") > 1:
                continue
            p = hf_hub_download(repo_id=up_repo, filename=fn, revision=up_sha)
            dest = up_slug_dir / fn
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(Path(p).read_bytes())
            fetched_up.append(fn)

        up_card_data = up_info.card_data.to_dict() if up_info.card_data else {}
        summary[slug] = {
            "repo_id": repo_id,
            "private": bool(info.private),
            "sha": info.sha,
            "tags": list(info.tags or []),
            "siblings": siblings,
            "downloaded_meta": dl_files,
            "upstream_repo": up_repo,
            "upstream_sha": up_sha,
            "upstream_card_license": up_card_data.get("license"),
            "upstream_card_license_name": up_card_data.get("license_name"),
            "upstream_card_license_link": up_card_data.get("license_link"),
            "upstream_lic_files": fetched_up,
        }

    url_probes = {
        "gpt_oss_blob": check_url("https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE"),
        "mistral_blob": check_url("https://huggingface.co/mistralai/Devstral-Small-2-24B-Instruct-2512/blob/d9ff3a2e073c5593f4d4fef4513eb067e862839f/LICENSE"),
        "apache_canonical": check_url("https://www.apache.org/licenses/LICENSE-2.0.txt"),
        "nemotron_blob": check_url("https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE"),
        "muse_blob": check_url("https://huggingface.co/meta-models/Muse-Glimmer-30B/blob/1297fd7dfeac4598948a5d15886968435c81c2b7/LICENSE"),
        "gemma4_blob": check_url("https://huggingface.co/google/gemma-4-31B-it/blob/842da3794eaa0b77d5f08bae87a17459d91ff475/LICENSE"),
        "gemma4_ai_google": check_url("https://ai.google.dev/gemma/docs/gemma_4_license"),
        "qwen4_blob": check_url("https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE"),
    }
    out = {"repos": summary, "url_probes": url_probes}
    (BASE_DIR / "inspect_summary.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
