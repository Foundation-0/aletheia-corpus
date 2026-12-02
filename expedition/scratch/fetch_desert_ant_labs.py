#!/usr/bin/env python3
"""Wave-36 / Portal 346: one-pass metadata excavation of HF org desert-ant-labs.

Metadata only (README <= 24 KiB, config.json, file trees, API JSON).
No weight binaries are downloaded.
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

from huggingface_hub import HfApi, hf_hub_url

ORG = "desert-ant-labs"
OUT = Path(__file__).resolve().parent
HDRS = {"User-Agent": "expedition-wave36/1.0 (metadata-only)"}
CAP = 24 * 1024
URL_RE = re.compile(r"https?://[^\s\)\]\"'<>`\\]+")
GH_RE = re.compile(r"github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)")
SKIP_OWNERS = {
    "orgs", "topics", "collections", "sponsors", "apps", "settings", "features",
    "about", "pricing", "login", "join", "notifications", "explore", "marketplace",
    "pulls", "issues", "codespaces", "packages", "stars", "watching", "account",
    "organizations", "enterprise", "team", "security", "customer-stories", "readme",
    "site", "mobile", "events", "trending", "search", "new", "import",
}
WEIGHT_RE = re.compile(r"\.(gguf|onnx|safetensors|bin|pt|pth|ckpt|tflite|msgpack|h5|ot)$", re.I)
BENCH_RE = re.compile(r"(\d+(\.\d+)?\s*(ms|tokens/s|tok/s)|benchmark|latency|accuracy|\bF1\b|\bparams?\b|\bMiB\b|\bMB\b)", re.I)

api = HfApi()
T0 = time.time()


def ser(x):
    if x is None or isinstance(x, (str, int, float, bool)):
        return x
    if isinstance(x, dict):
        return {str(k): ser(v) for k, v in x.items()}
    if isinstance(x, (list, tuple, set)):
        return [ser(v) for v in x]
    if hasattr(x, "__dict__"):
        return {k: ser(v) for k, v in vars(x).items() if not k.startswith("_")}
    return str(x)


def get(url, cap=None, timeout=20):
    req = urllib.request.Request(url, headers=HDRS)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read(cap) if cap else r.read()


def get_json(url):
    try:
        return json.loads(get(url).decode("utf-8", "replace"))
    except Exception as e:
        return {"_error": f"{type(e).__name__}: {e}"}


def urls_in(text):
    out = []
    for u in URL_RE.findall(text or ""):
        u = u.rstrip(".,;:\\")
        if u not in out:
            out.append(u)
    return out


def list_kind(kind):
    fn = {"model": api.list_models, "dataset": api.list_datasets, "space": api.list_spaces}[kind]
    try:
        try:
            return [ser(m) for m in fn(author=ORG, full=True, files_metadata=True)]
        except TypeError:
            return [ser(m) for m in fn(author=ORG, full=True)]
    except Exception as e:
        print(f"[warn] list_{kind}s failed: {e}", file=sys.stderr)
        return []


def fetch_repo(kind, info):
    rid = info.get("id")
    sibs = info.get("siblings") or []
    names = [s.get("rfilename") for s in sibs if isinstance(s, dict)]
    rec = {"kind": kind, "id": rid, "info": info, "readme": None, "config": None, "urls": []}
    texts = []
    if "README.md" in names:
        try:
            txt = get(hf_hub_url(rid, "README.md", repo_type=kind), cap=CAP).decode("utf-8", "replace")
            rec["readme"] = txt
            texts.append(txt)
        except Exception as e:
            rec["readme_error"] = str(e)
    if "config.json" in names:
        try:
            txt = get(hf_hub_url(rid, "config.json", repo_type=kind)).decode("utf-8", "replace")
            rec["config"] = txt
            texts.append(txt)
            try:
                rec["config_json"] = json.loads(txt)
            except Exception:
                pass
        except Exception as e:
            rec["config_error"] = str(e)
    blob = "\n".join(texts) + "\n" + json.dumps(info, default=str)
    rec["urls"] = urls_in(blob)
    cd = info.get("card_data") or {}
    tags = info.get("tags") or []
    if not isinstance(cd, dict):
        cd = {}
    rec["license"] = cd.get("license") or next(
        (t.split(":", 1)[1] for t in tags if isinstance(t, str) and t.startswith("license:")), None)
    rec["base_model"] = cd.get("base_model") or next(
        (t.split(":", 1)[1] for t in tags if isinstance(t, str) and t.startswith("base_model:")), None)
    st = info.get("safetensors") or {}
    rec["params"] = st.get("total") if isinstance(st, dict) else None
    sizes = [s.get("size") for s in sibs if isinstance(s, dict) and isinstance(s.get("size"), int)]
    rec["total_bytes"] = sum(sizes) if sizes else None
    rec["weight_files"] = [
        {"name": s.get("rfilename"), "size": s.get("size")}
        for s in sibs if isinstance(s, dict) and WEIGHT_RE.search(s.get("rfilename") or "")
    ]
    rec["param_mentions"] = re.findall(
        r"(\d+(?:\.\d+)?)\s*([MBK])\s*(?:param|parameters)", rec.get("readme") or "", re.I)[:8]
    rec["benchmark_lines"] = [
        ln.strip() for ln in (rec.get("readme") or "").splitlines() if BENCH_RE.search(ln)
    ][:16]
    return rec


def gh_api(path):
    try:
        p = subprocess.run(["gh", "api", path], capture_output=True, text=True, timeout=25)
        if p.returncode == 0:
            return json.loads(p.stdout)
    except Exception:
        pass
    return get_json("https://api.github.com/" + path)


def github_repo(full):
    o, r = full.split("/", 1)
    meta = gh_api(f"repos/{o}/{r}")
    rec = {"full_name": full, "meta": meta}
    if isinstance(meta, dict) and meta.get("full_name"):
        rec["private"] = meta.get("private")
        rec["license"] = (meta.get("license") or {}).get("spdx_id")
        rec["default_branch"] = meta.get("default_branch")
        br = gh_api(f"repos/{o}/{r}/branches?per_page=100")
        rec["branches"] = [b.get("name") for b in br] if isinstance(br, list) else br
        if isinstance(rec["branches"], list):
            rec["non_main_branches"] = [b for b in rec["branches"] if b != "main"]
        prs = gh_api(f"repos/{o}/{r}/pulls?state=open&per_page=100")
        rec["open_prs"] = [
            {"number": p.get("number"), "title": p.get("title"),
             "user": (p.get("user") or {}).get("login")} for p in prs
        ] if isinstance(prs, list) else prs
        ct = gh_api(f"repos/{o}/{r}/contents/")
        rec["top_level"] = [c.get("name") for c in ct] if isinstance(ct, list) else ct
    return rec


def main():
    raw = {"org": ORG, "wave": 36, "portal": 346, "fetched_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    raw["org_profile"] = get_json(f"https://huggingface.co/api/organizations/{ORG}/overview")
    if isinstance(raw["org_profile"], dict) and "_error" in raw["org_profile"]:
        raw["org_profile_alt"] = get_json(f"https://huggingface.co/api/organizations/{ORG}")

    models, datasets, spaces = list_kind("model"), list_kind("dataset"), list_kind("space")
    try:
        collections = [ser(c) for c in api.list_collections(owner=ORG)]
    except Exception as e:
        collections = [{"_error": str(e)}]
    raw["models"], raw["datasets"], raw["spaces"], raw["collections"] = models, datasets, spaces, collections

    repos = [("model", m) for m in models] + [("dataset", d) for d in datasets] + [("space", s) for s in spaces]
    fetched = []
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(fetch_repo, k, i) for k, i in repos]
        for f in cf.as_completed(futs):
            try:
                fetched.append(f.result())
            except Exception as e:
                print(f"[warn] fetch_repo failed: {e}", file=sys.stderr)
    fetched.sort(key=lambda r: (r["kind"], r["id"] or ""))
    raw["fetched"] = fetched

    gh_found = set()
    blobs = [json.dumps(raw.get("org_profile"), default=str), json.dumps(raw.get("org_profile_alt"), default=str)]
    blobs += [json.dumps(r, default=str) for r in fetched]
    blobs += [json.dumps(c, default=str) for c in collections]
    for blob in blobs:
        for m in GH_RE.finditer(blob or ""):
            o, r = m.group(1), m.group(2).removesuffix(".git")
            if o.lower() in SKIP_OWNERS:
                continue
            gh_found.add(f"{o}/{r}")
    gh_recs = []
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(github_repo, g) for g in sorted(gh_found)[:16]]
        for f in cf.as_completed(futs):
            try:
                gh_recs.append(f.result())
            except Exception as e:
                print(f"[warn] github_repo failed: {e}", file=sys.stderr)
    gh_recs.sort(key=lambda g: g["full_name"])
    raw["github"] = gh_recs

    # ---- cycle-safe outbound DAG ----
    nodes, edges = {}, []

    def node(nid, kind, **meta):
        if nid not in nodes:
            nodes[nid] = {"id": nid, "kind": kind, **meta}

    def edge(src, dst):
        e = {"src": src, "dst": dst}
        if e not in edges:
            edges.append(e)

    orgnid = f"hf:org/{ORG}"
    node(orgnid, "hf_org")
    for r in fetched:
        nid = f"hf:{r['kind']}/{r['id']}"
        node(nid, "hf_" + r["kind"], license=r.get("license"), total_bytes=r.get("total_bytes"))
        edge(orgnid, nid)
        for u in r["urls"]:
            m = GH_RE.search(u)
            if m and m.group(1).lower() not in SKIP_OWNERS:
                dst = f"github:{m.group(1)}/{m.group(2).removesuffix('.git')}"
                node(dst, "github_repo")
            else:
                dst = u
                node(dst, "url")
            edge(nid, dst)
    for g in gh_recs:
        nid = f"github:{g['full_name']}"
        node(nid, "github_repo", private=g.get("private"), license=g.get("license"))
        hp = (g.get("meta") or {}).get("homepage")
        if hp:
            node(hp, "url")
            edge(nid, hp)
    adj = {}
    for e in edges:
        adj.setdefault(e["src"], []).append(e["dst"])
    color, cycles = {}, []

    def dfs(u, stack):
        color[u] = 1
        for v in adj.get(u, []):
            if color.get(v) == 1:
                cycles.append(stack[stack.index(v):] + [v] if v in stack else [u, v])
            elif color.get(v, 0) == 0:
                dfs(v, stack + [v])
        color[u] = 2

    for n in nodes:
        if color.get(n, 0) == 0:
            dfs(n, [n])
    dag = {"nodes": list(nodes.values()), "edges": edges, "cycles": cycles, "acyclic": not cycles}

    (OUT / "WAVE36_DESERT_ANT_LABS_RAW.json").write_text(json.dumps(raw, indent=1, default=str))
    (OUT / "WAVE36_DESERT_ANT_LABS_DAG.json").write_text(json.dumps(dag, indent=1))

    # ---- compact summary ----
    print(f"ORG {ORG} | models={len(models)} datasets={len(datasets)} spaces={len(spaces)} "
          f"collections={len(collections)} github={len(gh_recs)} | nodes={len(nodes)} edges={len(edges)} "
          f"cycles={len(cycles)} | elapsed={time.time() - T0:.1f}s")
    prof = raw.get("org_profile") or {}
    if isinstance(prof, dict) and not prof.get("_error"):
        print("PROFILE:", json.dumps({k: prof.get(k) for k in ("name", "fullname", "description", "isPro", "numModels", "numDatasets", "numSpaces") if k in prof}, default=str)[:400])
    for r in fetched:
        fmts = sorted({Path(w["name"]).suffix.lstrip(".").lower() for w in r["weight_files"]})
        mb = f"{r['total_bytes'] / 1e6:.1f}MB" if r.get("total_bytes") else "?"
        print(f"{r['kind'].upper():7s} {r['id']} | task={r['info'].get('pipeline_tag')} | lic={r.get('license')} | "
              f"params={r.get('params')} | {mb} | fmt={','.join(fmts) or '-'} | base={r.get('base_model')} | "
              f"dl={r['info'].get('downloads')} likes={r['info'].get('likes')}")
        for w in r["weight_files"][:6]:
            print(f"        file {w['name']} {w['size']}B")
        for ln in r["benchmark_lines"][:4]:
            print(f"        bench: {ln[:150]}")
    for c in collections:
        if isinstance(c, dict) and c.get("slug"):
            print(f"COLL    {c.get('slug')} | {c.get('title')} | items={len(c.get('items') or [])}")
    for g in gh_recs:
        m = g.get("meta") or {}
        print(f"GITHUB  {g['full_name']} | private={g.get('private')} lic={g.get('license')} | "
              f"branches={g.get('branches')} | openPRs={len(g.get('open_prs') or []) if isinstance(g.get('open_prs'), list) else g.get('open_prs')} | "
              f"desc={str(m.get('description'))[:100]}")


if __name__ == "__main__":
    main()
