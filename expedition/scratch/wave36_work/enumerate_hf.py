#!/usr/bin/env python3
"""Wave-36 symmetric HF enumeration of desert-ant-labs (SOP-18). Metadata + small files only."""
import json
import re
import sys
from pathlib import Path

from huggingface_hub import HfApi
from huggingface_hub.utils import EntryNotFoundError, RepositoryNotFoundError

OUT = Path(__file__).resolve().parent
ORG = "desert-ant-labs"
api = HfApi()

SMALL_EXT = {".md", ".json", ".py", ".txt", ".yaml", ".yml", ".toml", ".html", ".js", ".css", ".swift", ".sh"}
MAX_SMALL = 400_000
SKIP_EXT = {".tflite", ".onnx", ".bin", ".safetensors", ".gguf", ".mlmodel", ".mlpackage", ".pt", ".pth",
            ".h5", ".task", ".bundle", ".zip", ".tar", ".gz", ".png", ".jpg", ".jpeg", ".gif", ".webp",
            ".wav", ".mp3", ".mp4", ".pdf", ".ico", ".svg", ".woff", ".woff2", ".ttf", ".otf", ".wasm", ".data"}


def save(name, obj):
    p = OUT / name
    p.write_text(json.dumps(obj, indent=2, sort_keys=True, default=str), encoding="utf-8")
    return p


def is_small_text(path, size):
    ext = Path(path).suffix.lower()
    if ext in SKIP_EXT:
        return False
    if ext in SMALL_EXT and (size is None or size <= MAX_SMALL):
        return True
    return False


def fetch_small(repo_id, repo_type, siblings):
    got = {}
    for s in siblings:
        path = s.rfilename
        size = getattr(s, "size", None)
        if not is_small_text(path, size):
            continue
        try:
            local = api.hf_hub_download(repo_id, path, repo_type=repo_type,
                                        local_dir=str(OUT / "files" / repo_type / repo_id.replace("/", "__")))
            got[path] = {"size": size, "local": str(local)}
        except Exception as e:
            got[path] = {"size": size, "error": repr(e)[:200]}
    return got


def extract_urls(text):
    return sorted(set(re.findall(r"https?://[^\s\)\"'<>\]\}]+", text)))


summary = {"org": ORG, "models": [], "datasets": [], "spaces": [], "collections": [], "errors": []}

try:
    overview = api.get_organization_overview(ORG) if hasattr(api, "get_organization_overview") else None
except Exception:
    overview = None
import urllib.request
def rest(url):
    req = urllib.request.Request(url, headers={"User-Agent": "expedition-wave36"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode())

org_meta = {}
for key, url in [
    ("overview", f"https://huggingface.co/api/organizations/{ORG}/overview"),
    ("members", f"https://huggingface.co/api/organizations/{ORG}/members"),
]:
    try:
        org_meta[key] = rest(url)
    except Exception as e:
        org_meta[key] = {"error": repr(e)[:200]}
save("org_meta.json", org_meta)

models = list(api.list_models(author=ORG, full=True, limit=200))
for m in models:
    rid = m.id
    entry = {"id": rid, "downloads": m.downloads, "likes": m.likes, "tags": m.tags,
             "pipeline_tag": m.pipeline_tag, "library_name": m.library_name,
             "created_at": str(m.created_at), "last_modified": str(m.last_modified),
             "private": m.private, "gated": m.gated}
    try:
        info = api.model_info(rid, files_metadata=True)
        entry["siblings"] = [{"path": s.rfilename, "size": getattr(s, "size", None)} for s in info.siblings]
        entry["total_bytes"] = sum(s.get("size") or 0 for s in entry["siblings"])
        entry["card_data"] = info.card_data.to_dict() if info.card_data else None
        entry["config"] = getattr(info, "config", None)
        entry["safetensors"] = getattr(info.safetensors, "total", None) if getattr(info, "safetensors", None) else None
        entry["files_fetched"] = fetch_small(rid, "model", info.siblings)
        urls = []
        for path, meta in entry["files_fetched"].items():
            if "local" in meta:
                urls += extract_urls(Path(meta["local"]).read_text(encoding="utf-8", errors="replace"))
        entry["outbound_urls"] = sorted(set(urls))
    except Exception as e:
        entry["error"] = repr(e)[:300]
        summary["errors"].append(f"model {rid}: {e!r}"[:200])
    summary["models"].append(entry)
    print(f"model {rid}: {entry.get('total_bytes', '?')} B, {len(entry.get('siblings', []))} files", flush=True)

datasets = list(api.list_datasets(author=ORG, full=True, limit=200))
for d in datasets:
    rid = d.id
    entry = {"id": rid, "downloads": d.downloads, "likes": d.likes, "tags": d.tags}
    try:
        info = api.dataset_info(rid, files_metadata=True)
        entry["siblings"] = [{"path": s.rfilename, "size": getattr(s, "size", None)} for s in info.siblings]
        entry["card_data"] = info.card_data.to_dict() if info.card_data else None
        entry["files_fetched"] = fetch_small(rid, "dataset", info.siblings)
    except Exception as e:
        entry["error"] = repr(e)[:300]
    summary["datasets"].append(entry)

spaces = list(api.list_spaces(author=ORG, full=True, limit=200))
for s in spaces:
    rid = s.id
    entry = {"id": rid, "likes": s.likes, "tags": s.tags, "sdk": s.sdk,
             "runtime": getattr(s, "runtime", None) and str(s.runtime)}
    try:
        info = api.space_info(rid, files_metadata=True)
        entry["siblings"] = [{"path": x.rfilename, "size": getattr(x, "size", None)} for x in info.siblings]
        entry["card_data"] = info.card_data.to_dict() if info.card_data else None
        entry["files_fetched"] = fetch_small(rid, "space", info.siblings)
        urls = []
        for path, meta in entry["files_fetched"].items():
            if "local" in meta:
                urls += extract_urls(Path(meta["local"]).read_text(encoding="utf-8", errors="replace"))
        entry["outbound_urls"] = sorted(set(urls))
    except Exception as e:
        entry["error"] = repr(e)[:300]
    summary["spaces"].append(entry)
    print(f"space {rid}: {len(entry.get('siblings', []))} files", flush=True)

try:
    cols = list(api.list_collections(owner=ORG))
    for c in cols:
        entry = {"slug": c.slug, "title": c.title, "description": c.description,
                 "is_upvote": getattr(c, "is_upvote", None), "items": len(c.items)}
        try:
            full = api.get_collection(c.slug)
            entry["items_detail"] = [{"type": i.item_type, "id": getattr(i, "item_id", None),
                                      "note": getattr(i, "note", None)} for i in full.items]
        except Exception as e:
            entry["detail_error"] = repr(e)[:200]
        summary["collections"].append(entry)
except Exception as e:
    summary["errors"].append(f"collections: {e!r}"[:200])

save("hf_summary.json", summary)
print("DONE models=%d datasets=%d spaces=%d collections=%d errors=%d" % (
    len(summary["models"]), len(summary["datasets"]), len(summary["spaces"]),
    len(summary["collections"]), len(summary["errors"])))
