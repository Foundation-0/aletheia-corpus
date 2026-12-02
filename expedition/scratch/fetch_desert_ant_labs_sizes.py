#!/usr/bin/env python3
"""Wave-36 patch pass: exact tree byte sizes + license text + config anatomy. Metadata only."""
import concurrent.futures as cf
import json
import re
import urllib.request
from pathlib import Path

OUT = Path(__file__).resolve().parent
RAW = OUT / "WAVE36_DESERT_ANT_LABS_RAW.json"
raw = json.loads(RAW.read_text())
HDRS = {"User-Agent": "expedition-wave36/1.0 (metadata-only)"}
LIC_RE = re.compile(r"licen[cs]e|terms of|permitted|commercial|redistribut|all rights reserved", re.I)
ARCH_RE = re.compile(r"params|parameters|million|distill|backbone|encoder|decoder|architecture|hidden|layers|transformer|bert|gemma|qwen|whisper", re.I)


def get(url, cap=None):
    req = urllib.request.Request(url, headers=HDRS)
    with urllib.request.urlopen(req, timeout=20) as r:
        return r.read(cap) if cap else r.read(), dict(r.headers)


def tree(kind, rid):
    url = f"https://huggingface.co/api/{kind}s/{rid}/tree/main?recursive=true"
    files = []
    while url:
        data, hdrs = get(url)
        files += json.loads(data)
        url = None
        link = hdrs.get("Link") or hdrs.get("link")
        if link and 'rel="next"' in link:
            url = link[link.index("<") + 1:link.index(">")]
    return files


def patch(rec):
    kind, rid = rec["kind"], rec["id"]
    try:
        files = tree(kind, rid)
        rows = []
        for f in files:
            if f.get("type") != "file":
                continue
            sz = f.get("size") or 0
            if isinstance(f.get("lfs"), dict) and f["lfs"].get("size"):
                sz = f["lfs"]["size"]
            rows.append({"path": f.get("path"), "size": sz})
        rec["tree_files"] = rows
        rec["tree_total_bytes"] = sum(r["size"] for r in rows)
    except Exception as e:
        rec["tree_error"] = str(e)
    names = [s.get("rfilename") or "" for s in (rec["info"].get("siblings") or []) if isinstance(s, dict)]
    for n in names:
        if re.fullmatch(r"(LICENSE|LICENCE|LICENSE\.md|LICENSE\.txt|LICENCE\.md|NOTICE|NOTICE\.md|COPYING)", n, re.I):
            try:
                rec["license_file"] = {"name": n, "text": get(f"https://huggingface.co/{rid}/resolve/main/{n}", cap=8192)[0].decode("utf-8", "replace")}
            except Exception as e:
                rec["license_file_error"] = str(e)
            break
    return rec


with cf.ThreadPoolExecutor(max_workers=8) as ex:
    patched = list(ex.map(patch, raw["fetched"]))
raw["fetched"] = patched

dagp = OUT / "WAVE36_DESERT_ANT_LABS_DAG.json"
dag = json.loads(dagp.read_text())
byid = {f"hf:{r['kind']}/{r['id']}": r for r in patched}
for n in dag["nodes"]:
    r = byid.get(n["id"])
    if r and r.get("tree_total_bytes"):
        n["total_bytes"] = r["tree_total_bytes"]
dagp.write_text(json.dumps(dag, indent=1))
RAW.write_text(json.dumps(raw, indent=1, default=str))

print("ORG_PROFILE:", json.dumps(raw.get("org_profile"), default=str)[:800])
print("ORG_PROFILE_ALT:", json.dumps(raw.get("org_profile_alt"), default=str)[:400])
for r in patched:
    tb = r.get("tree_total_bytes")
    print(f"\n=== {r['kind']} {r['id']} | tree_total={tb} ({tb/1e6:.1f} MB)" if tb else f"\n=== {r['kind']} {r['id']} | tree_error={r.get('tree_error')}")
    for w in sorted(r.get("tree_files") or [], key=lambda x: -x["size"])[:8]:
        print(f"  {w['size']:>12,} B  {w['path']}")
    rd = r.get("readme") or ""
    m = re.search(r"#+\s*Licen[cs]e[^\n]*\n(.{0,700})", rd, re.S | re.I)
    if m:
        print("  LICENSE-SECTION:", " ".join(m.group(1).split())[:650])
    lic_lines = [ln.strip() for ln in rd.splitlines() if LIC_RE.search(ln)][:5]
    for ln in lic_lines:
        print("  lic:", ln[:200])
    if r.get("license_file"):
        print("  LICENSE-FILE:", r["license_file"]["name"], " ".join(r["license_file"]["text"].split())[:600])
    cj = r.get("config_json")
    if isinstance(cj, dict):
        keys = {k: cj[k] for k in ("architectures", "model_type", "hidden_size", "num_hidden_layers", "num_attention_heads", "vocab_size", "torch_dtype", "quantization_config") if k in cj}
        print("  CONFIG:", json.dumps(keys, default=str)[:400])
    arch_lines = [ln.strip() for ln in rd.splitlines() if ARCH_RE.search(ln) and len(ln.strip()) > 20][:6]
    for ln in arch_lines:
        print("  arch:", ln[:200])
for g in raw.get("github") or []:
    m = g.get("meta") or {}
    print(f"\nGITHUB {g['full_name']}: private={g.get('private')} lic={g.get('license')} msg={m.get('message') or m.get('_error')}")
    if g.get("open_prs"):
        print("  openPRs:", json.dumps(g["open_prs"])[:400])
    if g.get("top_level"):
        print("  top_level:", g["top_level"])
    if isinstance(m, dict) and m.get("full_name"):
        print("  desc:", m.get("description"), "| stars:", m.get("stargazers_count"), "| homepage:", m.get("homepage"), "| created:", m.get("created_at"), "| pushed:", m.get("pushed_at"))
