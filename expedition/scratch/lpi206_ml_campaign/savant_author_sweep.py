#!/usr/bin/env python3
"""SOP-10 retroactive author-graph sweep across the W21 portal-wave roster.

Subcommands
-----------
enumerate : pull every public repo for every roster owner (paginated, cached,
            private repos hard-filtered) into savant_author_graph_inventory.json.
            Also expands the top non-bot contributors of magnitudedev/magnitude
            and checks the public Hugging Face jesdga models/datasets.
xref      : derive a compact excavated-vs-new cross-reference JSON from the
            inventory against cartography/frontier_portals.md.
deep      : SOP-9 deep inspection (README, tree, branches, open PRs, key source
            files, fork compare against upstream) for an explicit repo list.
interpose : run the SOP-19 Turn-0 interposition gate on a JSON spec of stripped
            bare operators and store one JSON receipt per portal.

All GitHub access goes through `gh api` with pagination and on-disk caching so
re-runs never burn rate limit twice. Only public data is read.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import re
import subprocess
import sys
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
CAMPAIGN = ROOT / "scratch" / "lpi206_ml_campaign"
WORK = CAMPAIGN / "savant_author_sweep"
CACHE = WORK / "_cache"
FRONTIER = ROOT / "cartography" / "frontier_portals.md"
INVENTORY = CAMPAIGN / "savant_author_graph_inventory.json"
XREF = CAMPAIGN / "savant_author_graph_xref.json"
INTERPOSE_TOOL = ROOT / "tools" / "portal_ingest_interpose.py"

# Roster: (login, group, note). Group labels match the prompt waves.
OWNERS: list[tuple[str, str, str]] = [
    ("jesdga95", "G1", "basalt quant builder (+ HF jesdga)"),
    ("magnitudedev", "G1", "magnitude agent stack"),
    ("meta-models", "G1", "muse-inference"),
    ("RitOnchain", "G1", "awesome-free-fable / awesome-free-ai-apis"),
    ("ErstinAn", "G1", "macro, titanprecond, bd3lms, HDLM"),
    ("fermionresearch", "G1", "eigen-swa, llama.cpp fork, phonon"),
    ("ai4s-research", "G1", "MinerU-Diffusion, OmniVoice"),
    ("gke-labs", "G1", "env-rl and ML/RL/sandbox/eval"),
    ("fredzzp", "G1", "open-dcoder-0.5B author"),
    ("hustvl", "G1", "diffusion / VLM / quantization"),
    ("tohoku-nlp", "G1", "sumi-7b and diffusion/LLM"),
    ("KellerJordan", "G1", "modded-nanogpt, Muon, speedruns"),
    ("lxe", "G2", "inference-optimization, ferrite, mgx"),
    ("kongtou20070406", "G2", "FERN-Looped-LM"),
    ("jaycewalzer1", "G2", "open-edith"),
    ("Cranot", "G2", "roam-code"),
    ("alesha-pro", "G2", "weird-silicon"),
    ("maximus-powers", "G2", "muat"),
    ("riverai-org", "G2", "godel"),
    ("jonathanmuller", "G2", "NoModem"),
    ("Sudhendra", "G2", "pretrain-index"),
    ("deepfates", "G2", "inky"),
    ("yuj1r0", "G3", "murph-conjecture, tractacus5152"),
    ("pml777", "G3", "collatz-cycle-bound"),
    ("aviv-stack", "G3", "matmul-explicit-schemes"),
    ("Goldbach-Proofs", "G3", "formal Goldbach work"),
    ("d3lefts", "G3", "math portal author"),
    ("theslyprofessor", "G3", "math portal author"),
    ("thomasprellberg", "G3", "math portal author"),
    ("1337isnot1337", "G3", "long-running math/ML portal author"),
]

BOT_HINTS = {"github-actions", "dependabot", "renovate", "copilot", "codex", "cursor", "devin"}
ML_SIGNAL = re.compile(
    r"diffus|dllm|discrete[- ]diffusion|flow[- ]match|quantiz|\bcuda\b|\bmetal\b|kernel|"
    r"pretrain|interpret|transformer|\bllm\b|language model|optimizer|muon|attention|\bmoe\b|"
    r"reinforcement|\brl\b|distill|inference|tokeniz|\bkv\b|speculat|\bml\b|machine learning|"
    r"training|checkpoint|safetensors|gguf|video|image gen|multimodal",
    re.IGNORECASE,
)
MATH_SIGNAL = re.compile(
    r"lean|mathlib|theorem|conjecture|proof|formaliz|collatz|goldbach|matmul|matrix multiplication|"
    r"strassen|zeta|riemann|ramsey|combinator|polytope|lattice|algebra|number theory|arithmetic",
    re.IGNORECASE,
)


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run_gh(args: list[str], timeout: int = 240) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(["gh", *args], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        stdout = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return subprocess.CompletedProcess(
            ["gh", *args], 124, stdout=stdout,
            stderr=(stderr + f"\n[timeout after {timeout}s]").strip())


def gh_api(path: str, paginate: bool = False, slurp: bool = False, refresh: bool = False):
    """Cached `gh api` call. Returns parsed JSON or {'__error__': ...}."""
    key = hashlib.sha256(f"{paginate}:{slurp}:{path}".encode()).hexdigest()
    cache_file = CACHE / f"{key}.json"
    if cache_file.exists() and not refresh:
        try:
            return json.loads(cache_file.read_text())
        except json.JSONDecodeError:
            cache_file.unlink()
    cmd = ["api", path]
    if paginate:
        cmd.append("--paginate")
    if slurp:
        cmd.append("--slurp")
    proc = run_gh(cmd)
    if proc.returncode != 0:
        return {"__error__": proc.stderr.strip()[:2000], "__path__": path}
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return {"__error__": f"json decode: {exc}", "__path__": path}
    CACHE.mkdir(parents=True, exist_ok=True)
    cache_file.write_text(json.dumps(data))
    return data


def gh_api_items(path: str, refresh: bool = False):
    """Paginated list endpoint -> flat list, or {'__error__': ...}."""
    data = gh_api(path, paginate=True, slurp=True, refresh=refresh)
    if isinstance(data, dict):
        return data
    if isinstance(data, list) and data and isinstance(data[0], list):
        flat: list = []
        for page in data:
            flat.extend(page)
        return flat
    return data


def gh_raw(path: str, refresh: bool = False) -> str:
    """Raw text file via contents API (Accept: raw). Cached separately."""
    key = hashlib.sha256(f"raw:{path}".encode()).hexdigest()
    cache_file = CACHE / f"{key}.txt"
    if cache_file.exists() and not refresh:
        return cache_file.read_text(errors="replace")
    proc = run_gh(["api", "-H", "Accept: application/vnd.github.raw", path])
    text = proc.stdout if proc.returncode == 0 else ""
    if proc.returncode != 0:
        return ""
    CACHE.mkdir(parents=True, exist_ok=True)
    cache_file.write_text(text)
    return text


def gh_api_jq(path: str, jq: str, refresh: bool = False):
    """Cached `gh api --jq` call that keeps responses small."""
    key = hashlib.sha256(f"jq:{jq}:{path}".encode()).hexdigest()
    cache_file = CACHE / f"{key}.json"
    if cache_file.exists() and not refresh:
        try:
            return json.loads(cache_file.read_text())
        except json.JSONDecodeError:
            cache_file.unlink()
    proc = run_gh(["api", path, "--jq", jq])
    if proc.returncode != 0:
        return {"__error__": proc.stderr.strip()[:1200]}
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError:
        data = {"__raw__": proc.stdout[:2000]}
    CACHE.mkdir(parents=True, exist_ok=True)
    cache_file.write_text(json.dumps(data))
    return data


def rate_limit_snapshot() -> dict:
    proc = run_gh(["api", "rate_limit"])
    if proc.returncode != 0:
        return {"__error__": proc.stderr.strip()[:500]}
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return {"__error__": "rate_limit json decode failed"}
    return {
        "core": data.get("resources", {}).get("core", {}),
        "graphql": data.get("resources", {}).get("graphql", {}),
        "captured_at_utc": utc_now(),
    }


def profile(login: str, refresh: bool = False) -> dict:
    data = gh_api(f"users/{login}", refresh=refresh)
    if not isinstance(data, dict) or "__error__" in data:
        return {}
    keep = ("login", "name", "type", "company", "blog", "location", "bio", "public_repos",
            "followers", "following", "created_at", "updated_at")
    return {k: data.get(k) for k in keep}


def enumerate_owner(login: str, group: str, note: str, refresh: bool = False) -> dict:
    repos = gh_api_items(f"users/{login}/repos?per_page=100&type=owner", refresh=refresh)
    source = f"users/{login}/repos"
    if isinstance(repos, dict) or not repos:
        alt = gh_api_items(f"orgs/{login}/repos?per_page=100", refresh=refresh)
        if not isinstance(alt, dict) and alt:
            repos = alt
            source = f"orgs/{login}/repos"
    entry: dict = {
        "login": login,
        "group": group,
        "note": note,
        "endpoint": source,
        "profile": profile(login, refresh=refresh),
        "repos": [],
        "errors": [],
    }
    if isinstance(repos, dict):
        entry["errors"].append(repos.get("__error__") or "repo enumeration failed")
        return entry
    seen: set[str] = set()
    for repo in repos:
        if not isinstance(repo, dict):
            continue
        if repo.get("private") is True or repo.get("visibility", "public") != "public":
            continue
        full = repo.get("full_name") or f"{login}/{repo.get('name')}"
        if full in seen:
            continue
        seen.add(full)
        repo["_group"] = group
        repo["_owner_note"] = note
        entry["repos"].append(repo)
    entry["repos"].sort(key=lambda r: r.get("pushed_at") or "", reverse=True)
    return entry


def hf_author(name: str) -> dict:
    out: dict = {"author": name, "captured_at_utc": utc_now()}
    for kind in ("models", "datasets", "spaces"):
        url = f"https://huggingface.co/api/{kind}?author={urllib.parse.quote(name)}&limit=1000"
        try:
            with urllib.request.urlopen(url, timeout=90) as resp:
                data = json.load(resp)
        except Exception as exc:  # noqa: BLE001 - honest error capture
            data = {"__error__": f"{type(exc).__name__}: {exc}"}
        if isinstance(data, list):
            data.sort(key=lambda m: (m.get("downloads") or 0, m.get("likes") or 0), reverse=True)
            out[kind] = [
                {
                    "id": m.get("id") or m.get("modelId"),
                    "likes": m.get("likes"),
                    "downloads": m.get("downloads"),
                    "pipeline_tag": m.get("pipeline_tag"),
                    "createdAt": m.get("createdAt"),
                    "lastModified": m.get("lastModified"),
                    "tags": (m.get("tags") or [])[:30],
                }
                for m in data
            ]
        else:
            out[kind] = data
    return out


def expand_contributors(owner_entry: dict, limit: int = 2, refresh: bool = False) -> list[str]:
    target = next((r for r in owner_entry["repos"] if (r.get("name") or "").lower() == "magnitude"), None)
    if target is None:
        return []
    contribs = gh_api_items(f"repos/{target['full_name']}/contributors?per_page=100", refresh=refresh)
    if isinstance(contribs, dict):
        return []
    picks: list[str] = []
    for c in contribs:
        login = (c.get("login") or "").strip()
        if not login or c.get("type") == "Bot" or login.endswith("[bot]"):
            continue
        if login.lower() in BOT_HINTS:
            continue
        picks.append(login)
        if len(picks) >= limit:
            break
    return picks


def frontier_text() -> str:
    if not FRONTIER.exists():
        return ""
    return FRONTIER.read_text(encoding="utf-8", errors="replace").lower()


def frontier_status(repo: dict, text: str) -> tuple[str, str]:
    """Return (status, evidence). Status: excavated_full_name | excavated_url | name_only | new."""
    full = (repo.get("full_name") or "").lower()
    name = (repo.get("name") or "").lower()
    if not full:
        return "new", ""
    if full in text:
        return "excavated_full_name", full
    if f"github.com/{full}" in text:
        return "excavated_url", f"github.com/{full}"
    if name and re.search(rf"(?<![\w.-]){re.escape(name)}(?![\w.-])", text):
        return "name_only", name
    return "new", ""


def load_inventory() -> dict:
    if not INVENTORY.exists():
        raise SystemExit(f"missing inventory: {INVENTORY}; run `savant_author_sweep.py enumerate` first")
    return json.loads(INVENTORY.read_text())


def cmd_enumerate(args: argparse.Namespace) -> int:
    WORK.mkdir(parents=True, exist_ok=True)
    CACHE.mkdir(parents=True, exist_ok=True)
    inv: dict = {
        "schema": "expedition.savant_author_graph_inventory.v1",
        "generated_at_utc": utc_now(),
        "owner_roster_source": "W21 portal waves (LPI-206..LPI-237)",
        "owners": {},
        "derived_owners": {},
        "huggingface": {},
        "rate_limit": rate_limit_snapshot(),
        "totals": {},
    }
    for login, group, note in OWNERS:
        entry = enumerate_owner(login, group, note, refresh=args.refresh)
        inv["owners"][login] = entry
        print(f"[{login}] repos={len(entry['repos'])} errors={len(entry['errors'])}", flush=True)
    if not args.no_contributors and "magnitudedev" in inv["owners"]:
        picks = expand_contributors(inv["owners"]["magnitudedev"], refresh=args.refresh)
        inv["magnitudedev_contributors"] = picks
        for login in picks:
            inv["derived_owners"][login] = enumerate_owner(
                login, "G1-derived", f"top contributor of magnitudedev/magnitude", refresh=args.refresh)
            print(f"[derived {login}] repos={len(inv['derived_owners'][login]['repos'])}", flush=True)
    if not args.no_hf:
        inv["huggingface"]["jesdga"] = hf_author("jesdga")
        print(f"[HF jesdga] models={len(inv['huggingface']['jesdga'].get('models', []))} "
              f"datasets={len(inv['huggingface']['jesdga'].get('datasets', []))}", flush=True)
    text = frontier_text()
    all_entries = list(inv["owners"].values()) + list(inv["derived_owners"].values())
    total = forks = known = new = name_only = 0
    for entry in all_entries:
        for repo in entry["repos"]:
            status, evidence = frontier_status(repo, text)
            repo["_frontier_status"] = status
            repo["_frontier_evidence"] = evidence
            total += 1
            forks += 1 if repo.get("fork") else 0
            known += 1 if status.startswith("excavated") else 0
            name_only += 1 if status == "name_only" else 0
            new += 1 if status == "new" else 0
    inv["totals"] = {
        "owners": len(inv["owners"]),
        "derived_owners": len(inv["derived_owners"]),
        "public_repos": total,
        "forks": forks,
        "already_excavated_full_name_or_url": known,
        "name_only_mention_needs_review": name_only,
        "newly_discovered": new,
    }
    INVENTORY.write_text(json.dumps(inv, indent=1, sort_keys=False))
    print(json.dumps(inv["totals"], indent=2))
    print(f"wrote {INVENTORY}")
    return 0


def cmd_xref(args: argparse.Namespace) -> int:
    inv = load_inventory()
    out: dict = {"schema": "expedition.savant_author_graph_xref.v1",
                 "generated_at_utc": utc_now(), "frontier": str(FRONTIER), "owners": {}}
    for login, entry in list(inv["owners"].items()) + list(inv.get("derived_owners", {}).items()):
        excavated, gems, name_only = [], [], []
        for repo in entry["repos"]:
            status = repo.get("_frontier_status", "new")
            item = {
                "repo": repo.get("full_name"),
                "url": repo.get("html_url"),
                "description": (repo.get("description") or "")[:220],
                "language": repo.get("language"),
                "stars": repo.get("stargazers_count"),
                "pushed_at": repo.get("pushed_at"),
                "fork": bool(repo.get("fork")),
                "parent": ((repo.get("parent") or {}).get("full_name")),
                "default_branch": repo.get("default_branch"),
                "license": ((repo.get("license") or {}).get("spdx_id")),
                "archived": repo.get("archived"),
                "topics": repo.get("topics") or [],
            }
            if status.startswith("excavated"):
                excavated.append(item)
            elif status == "name_only":
                name_only.append(item)
            else:
                gems.append(item)
        out["owners"][login] = {
            "total_public": len(entry["repos"]),
            "already_known": len(excavated),
            "name_only_needs_review": len(name_only),
            "new": len(gems),
            "excavated": excavated,
            "name_only": name_only,
            "new_repos": gems,
        }
    XREF.write_text(json.dumps(out, indent=1))
    for login, row in out["owners"].items():
        print(f"{login:24s} total={row['total_public']:3d} known={row['already_known']:3d} "
              f"name_only={row['name_only_needs_review']:2d} new={row['new']:3d}")
    print(f"wrote {XREF}")
    return 0


def pick_key_files(tree: list[dict], limit: int = 6) -> list[str]:
    """Rank tree blobs for SOP-9 source reading."""
    banned_dirs = (".github/", "assets/", "docs/", "examples/", "tests/", "test/", "benchmarks/",
                   "scripts/", "third_party/", "vendor/", "node_modules/", "datasets/")
    ext_weight = {
        ".py": 6, ".cu": 9, ".cuh": 9, ".metal": 9, ".c": 6, ".cpp": 7, ".h": 6, ".hpp": 7,
        ".rs": 7, ".jl": 6, ".lean": 10, ".ml": 8, ".mli": 6, ".ts": 5, ".tsx": 5, ".go": 5,
        ".toml": 2, ".yaml": 1, ".yml": 1, ".json": 1, ".md": 1, ".sh": 2, ".ipynb": 2,
    }
    keyword_bonus = re.compile(
        r"(model|train|diffus|kernel|attention|muon|optim|quant|infer|sample|denois|flow|"
        r"main|core|engine|layer|transformer|schedule|proof|theorem|conjecture)", re.IGNORECASE)
    scored: list[tuple[int, str]] = []
    for blob in tree:
        if blob.get("type") != "blob":
            continue
        path = blob.get("path") or ""
        low = path.lower()
        if any(seg in low for seg in banned_dirs):
            continue
        if low.endswith((".png", ".jpg", ".jpeg", ".gif", ".svg", ".pdf", ".safetensors", ".bin",
                         ".pt", ".pth", ".onnx", ".gguf", ".lock", ".csv", ".tsv", ".parquet")):
            continue
        ext = "." + low.rsplit(".", 1)[-1] if "." in low else ""
        score = ext_weight.get(ext, 0)
        if not score:
            continue
        depth = path.count("/")
        score += max(0, 4 - depth)
        if keyword_bonus.search(path):
            score += 4
        if low.startswith(("src/", "model", "kernel", "train")):
            score += 3
        scored.append((score, path))
    scored.sort(key=lambda t: (-t[0], t[1]))
    picked: list[str] = []
    for _, path in scored:
        if path in picked:
            continue
        picked.append(path)
        if len(picked) >= limit:
            break
    return picked


def cmd_deep(args: argparse.Namespace) -> int:
    inv = load_inventory()
    index: dict[str, dict] = {}
    for entry in list(inv["owners"].values()) + list(inv.get("derived_owners", {}).values()):
        for repo in entry["repos"]:
            index[repo["full_name"].lower()] = repo
    targets = [t.strip() for t in args.repos.split(",") if t.strip()]
    receipts: dict = {"schema": "expedition.savant_deep_inspect.v1", "generated_at_utc": utc_now(),
                     "repos": {}}
    for target in targets:
        meta_repo = index.get(target.lower())
        if meta_repo is None:
            receipts["repos"][target] = {"error": "not in inventory"}
            print(f"[deep {target}] ERROR not in inventory", flush=True)
            continue
        owner, name = target.split("/", 1)
        outdir = WORK / f"{owner}__{name}"
        outdir.mkdir(parents=True, exist_ok=True)
        default = meta_repo.get("default_branch") or "main"
        rec: dict = {
            "full_name": meta_repo.get("full_name"),
            "html_url": meta_repo.get("html_url"),
            "description": meta_repo.get("description"),
            "license": ((meta_repo.get("license") or {}).get("spdx_id")),
            "fork": bool(meta_repo.get("fork")),
            "parent": ((meta_repo.get("parent") or {}).get("full_name")),
            "default_branch": default,
            "stars": meta_repo.get("stargazers_count"),
            "pushed_at": meta_repo.get("pushed_at"),
            "topics": meta_repo.get("topics") or [],
        }
        commits = gh_api_items(f"repos/{target}/commits?per_page=3", refresh=args.refresh)
        if isinstance(commits, list) and commits:
            c0 = commits[0]
            rec["head_commit"] = {
                "sha": c0.get("sha"),
                "date": ((c0.get("commit") or {}).get("author") or {}).get("date"),
                "message": ((c0.get("commit") or {}).get("message") or "")[:500],
            }
            rec["recent_commits"] = [
                {"sha": c.get("sha"), "message": ((c.get("commit") or {}).get("message") or "")[:160]}
                for c in commits
            ]
        else:
            rec["head_commit"] = {"error": commits if isinstance(commits, dict) else "none"}
        branches = gh_api_items(f"repos/{target}/branches?per_page=100", refresh=args.refresh)
        rec["branches"] = [b.get("name") for b in branches] if isinstance(branches, list) else branches
        non_default = [b for b in (rec["branches"] or []) if b != default] if isinstance(rec["branches"], list) else []
        rec["non_default_branches"] = non_default
        pulls = gh_api_items(f"repos/{target}/pulls?state=open&per_page=100", refresh=args.refresh)
        if isinstance(pulls, list):
            rec["open_pulls"] = [
                {"number": p.get("number"), "title": p.get("title"), "draft": p.get("draft"),
                 "user": ((p.get("user") or {}).get("login")),
                 "head": ((p.get("head") or {}).get("label")),
                 "created_at": p.get("created_at")}
                for p in pulls
            ]
        else:
            rec["open_pulls"] = pulls
        tree_data = gh_api(f"repos/{target}/git/trees/{default}?recursive=1", refresh=args.refresh)
        tree = tree_data.get("tree", []) if isinstance(tree_data, dict) else []
        rec["tree_truncated"] = bool(tree_data.get("truncated")) if isinstance(tree_data, dict) else None
        rec["tree_entries"] = len(tree)
        (outdir / "tree.json").write_text(json.dumps(tree_data, indent=1)[:4_000_000])
        readme = gh_raw(f"repos/{target}/readme", refresh=args.refresh)
        if readme:
            (outdir / "README.md").write_text(readme)
        rec["readme_bytes"] = len(readme)
        key_files = pick_key_files(tree, limit=args.files)
        fetched = []
        for path in key_files:
            text = gh_raw(f"repos/{target}/contents/{urllib.parse.quote(path)}", refresh=args.refresh)
            if not text:
                continue
            safe = path.replace("/", "__")
            (outdir / f"file__{safe}").write_text(text[:400_000])
            fetched.append({"path": path, "bytes": len(text), "stored_as": f"file__{safe}"})
        rec["key_files"] = fetched
        if rec["fork"] and rec["parent"]:
            parent_meta = gh_api(f"repos/{rec['parent']}", refresh=args.refresh)
            parent_default = (parent_meta or {}).get("default_branch", "main") if isinstance(parent_meta, dict) else "main"
            cmp_data = gh_api(
                f"repos/{rec['parent']}/compare/{parent_default}...{owner}:{default}", refresh=args.refresh)
            if isinstance(cmp_data, dict) and "ahead_by" in cmp_data:
                rec["fork_compare"] = {
                    "upstream": rec["parent"], "upstream_default": parent_default,
                    "status": cmp_data.get("status"), "ahead_by": cmp_data.get("ahead_by"),
                    "behind_by": cmp_data.get("behind_by"), "total_commits": cmp_data.get("total_commits"),
                }
            else:
                rec["fork_compare"] = {"upstream": rec["parent"], "upstream_default": parent_default,
                                       "error": (cmp_data or {}).get("__error__", "compare failed")[:600]
                                       if isinstance(cmp_data, dict) else "compare failed"}
        rec["diffusion_continuity"] = bool(
            ML_SIGNAL.search(" ".join([name, rec.get("description") or "", " ".join(rec["topics"])]))
            and re.search(r"diffus|flow[- ]match|video|image|multimodal|denois", " ".join(
                [name, rec.get("description") or "", " ".join(rec["topics"])]), re.IGNORECASE))
        rec["ml_signal"] = bool(ML_SIGNAL.search(" ".join(
            [name, rec.get("description") or "", " ".join(rec["topics"])])))
        rec["math_signal"] = bool(MATH_SIGNAL.search(" ".join(
            [name, rec.get("description") or "", " ".join(rec["topics"])])))
        receipts["repos"][target] = rec
        (outdir / "meta.json").write_text(json.dumps(rec, indent=1))
        print(f"[deep {target}] branches={len(rec['non_default_branches'])} prs="
              f"{len(rec['open_pulls']) if isinstance(rec['open_pulls'], list) else 'ERR'} "
              f"files={len(fetched)} readme={len(readme)}B diff={rec['diffusion_continuity']}", flush=True)
    receipt_path = WORK / "deep_inspect_receipts.json"
    receipt_path.write_text(json.dumps(receipts, indent=1))
    print(f"wrote {receipt_path}")
    return 0


def cmd_interpose(args: argparse.Namespace) -> int:
    spec_path = Path(args.spec)
    if not spec_path.is_file():
        raise SystemExit(f"missing interpose spec: {spec_path}")
    spec = json.loads(spec_path.read_text())
    entries = spec.get("portals", spec if isinstance(spec, list) else [])
    receipts: dict = {"schema": "expedition.sop19_receipts.v1", "generated_at_utc": utc_now(),
                      "spec": str(spec_path), "receipts": {}}
    for entry in entries:
        ident = entry.get("id") or "portal"
        title = entry.get("title") or ident
        text = entry.get("text") or ""
        if not text.strip():
            receipts["receipts"][ident] = {"error": "empty operator text"}
            continue
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(INTERPOSE_TOOL), "--title", title, "--text", text,
             "--json", "--top-k", str(args.top_k)],
            capture_output=True, text=True, cwd=str(ROOT),
            env={**dict(__import__("os").environ), "PYTHONDONTWRITEBYTECODE": "1"},
            timeout=600,
        )
        if proc.returncode != 0:
            payload = {"error": proc.stderr.strip()[:2000]}
        else:
            try:
                payload = json.loads(proc.stdout)
            except json.JSONDecodeError:
                payload = {"error": "json decode failed", "stdout": proc.stdout[:2000]}
        receipts["receipts"][ident] = payload
        target = WORK / f"interpose_{ident}.json"
        target.write_text(json.dumps(payload, indent=1, sort_keys=True))
        pillars = payload.get("pillars_hit") if isinstance(payload, dict) else None
        hits = len(payload.get("rag_hits", [])) if isinstance(payload, dict) else 0
        print(f"[interpose {ident}] pillars={pillars} rag_hits={hits} -> {target.name}", flush=True)
    out = WORK / "interpose_receipts.json"
    out.write_text(json.dumps(receipts, indent=1, sort_keys=True))
    print(f"wrote {out}")
    return 0


def cmd_forks(args: argparse.Namespace) -> int:
    """Compare every public fork against upstream: ahead commits, extra branches, open PRs."""
    inv = load_inventory()
    survey: dict = {"schema": "expedition.savant_fork_survey.v1", "generated_at_utc": utc_now(),
                    "forks": {}, "totals": {}}
    entries = list(inv["owners"].values()) + list(inv.get("derived_owners", {}).values())
    fork_repos = [r for e in entries for r in e["repos"] if r.get("fork")]
    if args.limit:
        fork_repos = fork_repos[: args.limit]
    modified = mirrors = failed = 0
    for i, repo in enumerate(fork_repos, 1):
        full = repo["full_name"]
        parent = repo.get("parent") or {}
        parent_full = parent.get("full_name")
        parent_default = parent.get("default_branch") or "main"
        fork_default = repo.get("default_branch") or "main"
        owner = (repo.get("owner") or {}).get("login") or full.split("/")[0]
        if not parent_full:
            # list endpoint omits parent metadata; single-repo endpoint has it
            enrich = gh_api_jq(
                f"repos/{full}",
                "{fork: .fork, parent: .parent.full_name, parent_default: .parent.default_branch, source: .source.full_name}",
                refresh=args.refresh)
            if isinstance(enrich, dict) and enrich.get("parent"):
                parent_full = enrich["parent"]
                parent_default = enrich.get("parent_default") or "main"
        rec: dict = {
            "repo": full, "url": repo.get("html_url"), "pushed_at": repo.get("pushed_at"),
            "stars": repo.get("stargazers_count"), "parent": parent_full,
            "parent_default": parent_default, "fork_default": fork_default,
            "description": (repo.get("description") or "")[:200],
        }
        if not parent_full:
            rec["error"] = "no parent metadata"
            failed += 1
            survey["forks"][full] = rec
            continue
        cmp_data = gh_api_jq(
            f"repos/{parent_full}/compare/{parent_default}...{owner}:{fork_default}",
            "{status: .status, ahead_by: .ahead_by, behind_by: .behind_by, total_commits: .total_commits}",
            refresh=args.refresh)
        rec["compare"] = cmp_data
        branches = gh_api_items(f"repos/{full}/branches?per_page=100", refresh=args.refresh)
        branch_names = [b.get("name") for b in branches] if isinstance(branches, list) else []
        rec["branches"] = branch_names if branch_names else branches
        upstream_names = {parent_default, "main", "master"}
        extra = [b for b in branch_names if b and b not in upstream_names]
        rec["extra_branches"] = extra
        ahead = cmp_data.get("ahead_by", 0) if isinstance(cmp_data, dict) and "ahead_by" in cmp_data else 0
        rec["open_pulls"] = []
        if ahead or extra:
            pulls = gh_api_items(f"repos/{full}/pulls?state=open&per_page=100", refresh=args.refresh)
            if isinstance(pulls, list):
                rec["open_pulls"] = [
                    {"number": p.get("number"), "title": p.get("title"), "head": ((p.get("head") or {}).get("ref")),
                     "user": ((p.get("user") or {}).get("login")), "created_at": p.get("created_at")}
                    for p in pulls
                ]
            else:
                rec["open_pulls"] = pulls
        rec["modified"] = bool(ahead or extra or rec["open_pulls"])
        if rec["modified"]:
            modified += 1
        else:
            mirrors += 1
        survey["forks"][full] = rec
        if i % 25 == 0:
            print(f"  [{i}/{len(fork_repos)}] modified={modified} mirrors={mirrors} failed={failed}", flush=True)
    survey["totals"] = {"forks_checked": len(fork_repos), "modified": modified,
                        "pure_mirrors": mirrors, "failed": failed}
    out = WORK / "savant_fork_survey.json"
    out.write_text(json.dumps(survey, indent=1))
    print(json.dumps(survey["totals"], indent=2))
    print(f"wrote {out}")
    return 0


def cmd_summary(args: argparse.Namespace) -> int:
    inv = load_inventory()
    for login, entry in inv["owners"].items():
        groups: dict[str, int] = {}
        for repo in entry["repos"]:
            groups[repo.get("_frontier_status", "?")] = groups.get(repo.get("_frontier_status", "?"), 0) + 1
        top = entry["repos"][0] if entry["repos"] else {}
        print(f"{login:22s} {len(entry['repos']):3d} repos  {json.dumps(groups)}  last={top.get('name')}")
    for login, entry in inv.get("derived_owners", {}).items():
        print(f"~{login:21s} {len(entry['repos']):3d} repos (derived)")
    print(json.dumps(inv.get("totals", {}), indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="W21 SOP-10 author-graph sweep helper")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("enumerate", help="pull all public repos for the roster")
    p.add_argument("--refresh", action="store_true", help="ignore the on-disk API cache")
    p.add_argument("--no-hf", action="store_true")
    p.add_argument("--no-contributors", action="store_true")
    p.set_defaults(func=cmd_enumerate)
    p = sub.add_parser("xref", help="cross-reference inventory against frontier_portals.md")
    p.set_defaults(func=cmd_xref)
    p = sub.add_parser("deep", help="SOP-9 deep inspection for an explicit repo list")
    p.add_argument("--repos", required=True, help="comma separated owner/repo list")
    p.add_argument("--files", type=int, default=6, help="key source files per repo")
    p.add_argument("--refresh", action="store_true")
    p.set_defaults(func=cmd_deep)
    p = sub.add_parser("interpose", help="run the SOP-19 gate over a JSON operator spec")
    p.add_argument("--spec", required=True)
    p.add_argument("--top-k", type=int, default=8)
    p.set_defaults(func=cmd_interpose)
    p = sub.add_parser("summary", help="compact per-owner table")
    p.set_defaults(func=cmd_summary)
    p = sub.add_parser("forks", help="survey every fork for ahead commits, extra branches, open PRs")
    p.add_argument("--refresh", action="store_true")
    p.add_argument("--limit", type=int, default=0, help="debug: cap the number of forks")
    p.set_defaults(func=cmd_forks)
    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
