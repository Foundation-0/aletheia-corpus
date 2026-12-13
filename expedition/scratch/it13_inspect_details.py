#!/usr/bin/env python3
"""Inspect all ahrazzle conflicts, unknown mergeability, and >=13:50Z reviews/comments from It13."""
import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it12_raw.json") as f:
    it12 = json.load(f)
with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it13_raw.json") as f:
    it13 = json.load(f)

m12 = {f"{p['repo']}#{p['number']}": p for p in it12.get("open_f0_prs", [])}
m13 = {f"{p['repo']}#{p['number']}": p for p in it13.get("open_f0_prs", [])}

print("=== AHRAZZLE CONFLICTING / UNKNOWN IN IT13 ===")
for k, p in sorted(m13.items()):
    au = (p.get("author") or {}).get("login")
    if au != "ahrazzle":
        continue
    if p.get("mergeable") in ("CONFLICTING", "UNKNOWN") or p.get("mergeStateStatus") == "DIRTY":
        prev = m12.get(k, {}).get("mergeable", "NEW")
        print(f"  {k} [{p['headRefName']}] prev={prev} -> now={p['mergeable']}/{p['mergeStateStatus']} rd={p['reviewDecision']}")

print("\n=== ALL >=13:50Z REVIEWS / COMMENTS / INLINE ON AHRAZZLE PRs (AND BI0#3 FOR CONTEXT) ===")
seen = set()
for p in list(it13.get("open_f0_prs", [])) + list(it13.get("watched_prs", [])):
    k = f"{p['repo']}#{p['number']}"
    if k in seen:
        continue
    seen.add(k)
    au = (p.get("author") or {}).get("login")
    if au != "ahrazzle":
        continue
    for r in (p.get("reviews") or {}).get("nodes") or []:
        if (r.get("submittedAt") or "") >= "2026-12-13T13:50:00Z":
            body = (r.get("body") or "").replace("\n", " ")[:220]
            print(f"  REV {k} by={(r.get('author') or {}).get('login')} st={r.get('state')} at={r.get('submittedAt')} :: {body}")
    for c in (p.get("comments") or {}).get("nodes") or []:
        if (c.get("createdAt") or "") >= "2026-12-13T13:50:00Z":
            body = (c.get("body") or "").replace("\n", " ")[:220]
            print(f"  CMT {k} by={(c.get('author') or {}).get('login')} at={c.get('createdAt')} :: {body}")
    for t in (p.get("reviewThreads") or {}).get("nodes") or []:
        for tc in (t.get("comments") or {}).get("nodes") or []:
            if (tc.get("createdAt") or "") >= "2026-12-13T13:50:00Z":
                body = (tc.get("body") or "").replace("\n", " ")[:220]
                print(f"  INLINE {k} {t.get('path')}:{t.get('line')} res={t.get('isResolved')} out={t.get('isOutdated')} by={(tc.get('author') or {}).get('login')} at={tc.get('createdAt')} :: {body}")

print("\n=== NON-AHRAZZLE >=13:50Z REVIEWS / COMMENTS SUMMARY ===")
seen = set()
for p in list(it13.get("open_f0_prs", [])) + list(it13.get("watched_prs", [])):
    k = f"{p['repo']}#{p['number']}"
    if k in seen:
        continue
    seen.add(k)
    au = (p.get("author") or {}).get("login")
    if au == "ahrazzle":
        continue
    ev = []
    for r in (p.get("reviews") or {}).get("nodes") or []:
        if (r.get("submittedAt") or "") >= "2026-12-13T13:50:00Z":
            ev.append(f"REV({(r.get('author') or {}).get('login')}:{r.get('state')}@{r.get('submittedAt')})")
    for c in (p.get("comments") or {}).get("nodes") or []:
        if (c.get("createdAt") or "") >= "2026-12-13T13:50:00Z":
            ev.append(f"CMT({(c.get('author') or {}).get('login')}@{c.get('createdAt')})")
    if ev:
        print(f"  {k} [{au}] :: {', '.join(ev)}")
