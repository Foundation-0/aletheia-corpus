#!/usr/bin/env python3
"""W13-C4: 100%-local digest of every saved weft PR and branch.

Reads only local snapshot files:
  w13c_weft/prs_open.json, prs_merged.json, pr_meta/*.json, branches.txt,
  w13c_weft/w13c2/{open_flat,merged,branches_flat}.json,
  w13c_weft/w13c3/branch_evidence.json

Prints a structured digest (title, body excerpt, changed paths, metric cues)
for every item and flags any item matching an inference/LLM/quant/KV/
attention/MoE/routing/kernel/speculative/numerics/GPU/CUDA/Metal/Triton/
memory-bandwidth/cache keyword.  Also writes full_digest.json next to this
script for machine-readable disposition work.

Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B build_full_weft_digest.py
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
META = HERE / "pr_meta"

FLAG_PATTERNS = {
    "inference": r"\binference\b|\bserving\b|\bdecode\b|\bprefill\b|\bthroughput\b|\blatency\b|\btok/s\b|\btokens?/s\b|\btoken generation\b|\blogits\b",
    "llm": r"\bLLM\b|\blanguage model\b|\btransformer\b|\btokeni[sz]|\bGPT\b|\bLlama\b|\bMistral\b|\bGemma\b|\bQwen\b|\bDeepSeek\b",
    "quant": r"\bquant|\bint[48]\b|\bfp[48]\b|\bnf4\b|\bbf16\b|\bfp16\b|\bbit(s)?[- ]?(per|width)\b|\bbpw\b|\bbpb\b|\bcodebook\b|\bscale(s)?\b",
    "kv": r"\bKV\b|\bkv[- ]?cache\b|\bpaged\b|\bcontext (window|length)\b",
    "attention": r"\battention\b|\bflash[- ]?att|\brope\b|\bsoftmax\b|\bQK",
    "moe": r"\bMoE\b|\bmixture[- ]of[- ]experts\b|\bexpert(s)?\b",
    "routing": r"\brouter\b|\brouting\b|\btop[- ]?k\b|\bdispatch\b|\bgating\b",
    "kernel": r"\bkernel\b|\bCUDA\b|\bTriton\b|\bMetal\b|\bshader\b|\bWGSL\b|\bSIMD\b|\bGEMM\b|\bGEMV\b|\bmatmul\b|\bdot product\b",
    "speculative": r"\bspeculat|\bdraft model\b|\bverify\b|\brewind\b|\brollback\b",
    "numerics": r"\bnumeric|\bresidual\b|\bSPD\b|\bCholesky\b|\bLDL|conjugate[- ]gradient|\bstagnation\b|\bprecision\b|\boverflow\b|\bunderflow\b|\bfloat(16|32|64)?\b",
    "gpu": r"\bGPU\b|\bCUDA\b|\bMPS\b|\bMetal\b|\bH200\b|\bA100\b|\bBlackwell\b|\bApple Silicon\b|\bdevice\b",
    "cuda": r"\bCUDA\b",
    "metal": r"\bMetal\b|\bMPS\b",
    "triton": r"\bTriton\b",
    "memory-bandwidth": r"\bbandwidth\b|\bmemory[- ]bound\b|\broofline\b|\bHBM\b|\bcache line\b|\bVRAM\b",
    "cache": r"\bcache\b",
}
FLAG_RE = {k: re.compile(v, re.I) for k, v in FLAG_PATTERNS.items()}

# Benchmark / metric cues: numbers carrying a unit or a metric name.
METRIC_RE = re.compile(
    r"(?:\b\d+(?:[.,]\d+)?(?:\s*[×x])?\s*(?:ms|µs|us|ns|s|sec|seconds|"
    r"tok/s|tokens/s|PPL|ppl|KL|bpb|bpw|GB|GiB|MiB|MB|Hz|W|Wh|%)\b)"
    r"|(?:\b(?:PPL|ppl|KL|bpb|bpw|latency|throughput|speedup|bits?[- ]per[- ](?:byte|weight))\b[^.;\n]{0,60})",
    re.I,
)


def _text(x):
    return x if isinstance(x, str) else ""


def metric_cues(body):
    seen, out = set(), []
    for m in METRIC_RE.finditer(body or ""):
        s = m.group(0).strip()
        if s.lower() not in seen:
            seen.add(s.lower())
            out.append(s)
    return out[:20]


def flags_for(text):
    return sorted(k for k, rx in FLAG_RE.items() if rx.search(text or ""))


def body_excerpt(body, limit=900):
    body = re.sub(r"<!--.*?-->", " ", body or "", flags=re.S)
    body = re.sub(r"<div>.*?</div>", " ", body, flags=re.S)
    body = re.sub(r"\s+", " ", body).strip()
    return body[:limit] + (" …" if len(body) > limit else "")


def load_prs():
    prs = {}
    for name, state in (("prs_open.json", "OPEN"), ("prs_merged.json", "MERGED")):
        for row in json.loads((HERE / name).read_text()):
            prs[row["number"]] = {
                "number": row["number"], "state": state, "title": row["title"],
                "url": row["url"], "headRefName": row.get("headRefName"),
                "mergedAt": row.get("mergedAt"),
            }
    for p in sorted(META.glob("*.json")):
        num = int(p.stem)
        m = json.loads(p.read_text())
        rec = prs.setdefault(num, {"number": num, "state": m.get("state", "?").upper(),
                                   "title": m.get("title", ""), "url": m.get("url", "")})
        rec.update({
            "title": m.get("title") or rec.get("title", ""),
            "headRefName": m.get("headRefName") or rec.get("headRefName"),
            "headRefOid": m.get("headRefOid"),
            "body": m.get("body") or "",
            "files": [f.get("path") for f in (m.get("files") or []) if f.get("path")],
            "additions": m.get("additions"), "deletions": m.get("deletions"),
            "mergedAt": m.get("mergedAt") or rec.get("mergedAt"),
        })
    return prs


def load_branches():
    ev = json.loads((HERE / "w13c3" / "branch_evidence.json").read_text())
    flat = {b["name"]: b for b in json.loads((HERE / "w13c2" / "branches_flat.json").read_text())}
    out = []
    for row in ev:
        name = row["name"]
        log = (row.get("log") or {}).get("stdout", "")
        files = []
        for line in (row.get("files") or {}).get("stdout", "").splitlines():
            parts = line.split("\t")
            if len(parts) >= 2:
                files.append(parts[-1])
        out.append({
            "name": name, "sha": row.get("sha") or flat.get(name, {}).get("commit", {}).get("sha"),
            "matched_pr": row.get("matched_pr"), "log": log.strip(),
            "stat": (row.get("stat") or {}).get("stdout", "").strip(),
            "files": files[:60], "file_count": len(files),
            "merged_into_main": name == "main",
        })
    return out


def main():
    prs = load_prs()
    branches = load_branches()
    open_prs = sorted(n for n, p in prs.items() if p["state"] == "OPEN")
    merged_prs = sorted(n for n, p in prs.items() if p["state"] == "MERGED")
    digest = {"counts": {"open": len(open_prs), "merged": len(merged_prs),
                         "branches": len(branches), "pr_meta": len(prs)},
              "prs": [], "branches": [], "flagged": []}

    def emit_pr(p):
        files = p.get("files") or []
        blob = " ".join([p["title"], p.get("body", ""), " ".join(files),
                         p.get("headRefName") or ""])
        fl = flags_for(blob)
        rec = {"kind": "PR", "number": p["number"], "state": p["state"],
               "title": p["title"], "head": p.get("headRefOid"),
               "branch": p.get("headRefName"), "files": files,
               "metrics": metric_cues(p.get("body", "")),
               "flags": fl, "body_excerpt": body_excerpt(p.get("body", ""))}
        digest["prs"].append(rec)
        if fl:
            digest["flagged"].append({"kind": "PR", "id": p["number"], "flags": fl})
        print(f"\n=== PR #{p['number']} [{p['state']}] {p['title']}")
        print(f"HEAD {p.get('headRefOid') or '?'}  BRANCH {p.get('headRefName') or '?'}  FILES {len(files)}")
        if files:
            print("PATHS " + " | ".join(files[:40]) + (" …" if len(files) > 40 else ""))
        if rec["metrics"]:
            print("METRIC_CUES " + " ; ".join(rec["metrics"]))
        if fl:
            print("FLAGS " + ",".join(fl))
        print("BODY " + rec["body_excerpt"])

    def emit_branch(b):
        blob = " ".join([b["name"], b["log"], b["stat"], " ".join(b["files"])])
        fl = flags_for(blob)
        rec = {"kind": "BRANCH", "name": b["name"], "sha": b["sha"],
               "matched_pr": b["matched_pr"], "file_count": b["file_count"],
               "files": b["files"], "metrics": metric_cues(blob), "flags": fl,
               "log": b["log"][:400], "stat": b["stat"][:600]}
        digest["branches"].append(rec)
        if fl:
            digest["flagged"].append({"kind": "BRANCH", "id": b["name"], "flags": fl})
        print(f"\n=== BRANCH {b['name']} @ {b['sha']}")
        print(f"MATCHED_PR {b['matched_pr']}  FILES {b['file_count']}")
        print("LOG " + " / ".join(b["log"].splitlines()[:3]))
        if b["files"]:
            print("PATHS " + " | ".join(b["files"][:30]) + (" …" if len(b["files"]) > 30 else ""))
        if rec["metrics"]:
            print("METRIC_CUES " + " ; ".join(rec["metrics"]))
        if fl:
            print("FLAGS " + ",".join(fl))

    print(f"# WEFT FULL LOCAL DIGEST  counts={digest['counts']}")
    print("\n## OPEN PRs")
    for n in open_prs:
        emit_pr(prs[n])
    print("\n## MERGED PRs")
    for n in merged_prs:
        emit_pr(prs[n])
    print("\n## BRANCHES")
    for b in branches:
        emit_branch(b)

    (HERE / "full_digest.json").write_text(json.dumps(digest, indent=1))
    fl = digest["flagged"]
    print(f"\n# FLAGGED {len(fl)} / {len(prs) + len(branches)} items "
          f"(PRs {sum(1 for x in fl if x['kind'] == 'PR')}, branches {sum(1 for x in fl if x['kind'] == 'BRANCH')})")
    print("# CATEGORY HITS " + ", ".join(
        f"{k}={sum(1 for x in fl if k in x['flags'])}" for k in FLAG_PATTERNS))


if __name__ == "__main__":
    main()
