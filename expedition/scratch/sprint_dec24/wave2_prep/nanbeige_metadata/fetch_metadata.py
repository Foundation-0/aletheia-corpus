"""Fetch only pinned public Hub metadata and explicitly named text files."""
import concurrent.futures
import json
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
HUB = "https://huggingface.co"
TARGET = "Nanbeige4.3-3B"
REPOS = (TARGET, TARGET + "-Dflash2", TARGET + "-GGUF", TARGET + "-Dflash2-GGUF",
         TARGET + "-INT4")
ALLOWLIST = {
    TARGET: ("config.json", "tokenizer_config.json", "README.md", "LICENSE",
             "configuration_nanbeige.py", "modeling_nanbeige.py", "model.safetensors.index.json"),
    TARGET + "-Dflash2": ("config.json", "README.md"),
    TARGET + "-GGUF": ("README.md",),
    TARGET + "-Dflash2-GGUF": ("README.md",),
    TARGET + "-INT4": ("README.md", "config.json"),
}


def read(path):
    with urlopen(HUB + path, timeout=30) as response:
        data = response.read(2_000_001)
    if len(data) > 2_000_000:
        raise ValueError(f"metadata cap exceeded: {path}")
    return data


def fetch(repo):
    directory = ROOT / repo
    directory.mkdir(exist_ok=True)
    info = json.loads(read(f"/api/models/Nanbeige/{repo}?blobs=true"))
    metadata = {name: info.get(name) for name in ("id", "sha", "safetensors", "library_name", "siblings")}
    metadata["license"] = (info.get("cardData") or {}).get("license")
    for name in ALLOWLIST[repo]:
        try:
            data = read(f"/Nanbeige/{repo}/resolve/{info['sha']}/{name}")
        except HTTPError as err:
            if name != "LICENSE" or err.code != 404:
                raise
            metadata["license_file_status"] = err.code
        else:
            (directory / name).write_bytes(data)
    (directory / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(repo, metadata["sha"], metadata["license"], metadata["safetensors"], len(metadata["siblings"]))


with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
    list(executor.map(fetch, REPOS))

repos = json.loads(read("/api/models?author=Nanbeige&limit=1000"))
(ROOT / "organization-models.json").write_text(json.dumps([repo["id"] for repo in repos], indent=2) + "\n")
