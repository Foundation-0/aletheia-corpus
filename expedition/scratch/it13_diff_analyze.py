#!/usr/bin/env python3
"""Diff It13 vs It12 GraphQL sweeps to find every new event, CI fail, conflict, review, or comment."""
import json

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it12_raw.json") as f:
    it12 = json.load(f)
with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it13_raw.json") as f:
    it13 = json.load(f)


def parse_checks(pr):
    commits = (pr.get("commits") or {}).get("nodes") or []
    if not commits:
        return {}, [], [], None
    c = commits[0].get("commit") or {}
    sha = (c.get("oid") or "")[:7]
    rollup = c.get("statusCheckRollup") or {}
    nodes = ((rollup.get("contexts") or {}).get("nodes")) or []
    counts, bad, pend = {}, [], []
    for n in nodes:
        if n.get("__typename") == "CheckRun":
            name = n.get("name") or "?"
            st = n.get("conclusion") or n.get("status") or "UNK"
        else:
            name = n.get("context") or "?"
            st = n.get("state") or "UNK"
        counts[st] = counts.get(st, 0) + 1
        if st in ("FAILURE", "ERROR", "TIMED_OUT", "ACTION_REQUIRED", "CANCELLED", "STARTUP_FAILURE"):
            bad.append(f"{name}:{st}")
        elif st in ("PENDING", "QUEUED", "IN_PROGRESS", "EXPECTED", "WAITING"):
            pend.append(f"{name}:{st}")
    return counts, bad, pend, sha


m12 = {f"{p['repo']}#{p['number']}": p for p in it12.get("open_f0_prs", [])}
m13 = {f"{p['repo']}#{p['number']}": p for p in it13.get("open_f0_prs", [])}

print(f"F0 open count: It12={len(m12)} -> It13={len(m13)} (delta={len(m13)-len(m12)})")
print("Disappeared:", sorted(set(m12) - set(m13)))
print("New open:", sorted(set(m13) - set(m12)))

print("\n=== ALL CHANGES ON EXISTING OPEN F0 PRs (It12 -> It13) ===")
for k in sorted(set(m12) & set(m13)):
    p12, p13 = m12[k], m13[k]
    c12, b12, pe12, s12 = parse_checks(p12)
    c13, b13, pe13, s13 = parse_checks(p13)
    au = (p13.get("author") or {}).get("login")
    diffs = []
    if s12 != s13:
        diffs.append(f"SHA {s12}->{s13}")
    if p12.get("mergeable") != p13.get("mergeable"):
        diffs.append(f"MERGE {p12.get('mergeable')}->{p13.get('mergeable')}")
    if p12.get("reviewDecision") != p13.get("reviewDecision"):
        diffs.append(f"RD {p12.get('reviewDecision')}->{p13.get('reviewDecision')}")
    if sorted(b12) != sorted(b13):
        diffs.append(f"BAD_CI {b12}->{b13}")
    if sorted(pe12) != sorted(pe13):
        diffs.append(f"PEND_CI {pe12}->{pe13}")
    revs12 = len((p12.get("reviews") or {}).get("nodes") or [])
    revs13 = len((p13.get("reviews") or {}).get("nodes") or [])
    last_rev12 = ((p12.get("reviews") or {}).get("nodes") or [{}])[-1].get("submittedAt")
    last_rev13 = ((p13.get("reviews") or {}).get("nodes") or [{}])[-1].get("submittedAt")
    if last_rev12 != last_rev13:
        diffs.append(f"NEW_REV({last_rev13})")
    last_cmt12 = ((p12.get("comments") or {}).get("nodes") or [{}])[-1].get("createdAt")
    last_cmt13 = ((p13.get("comments") or {}).get("nodes") or [{}])[-1].get("createdAt")
    if last_cmt12 != last_cmt13:
        diffs.append(f"NEW_CMT({last_cmt13})")
    t12 = len([t for t in (p12.get("reviewThreads") or {}).get("nodes") or [] if not t.get("isResolved")])
    t13 = len([t for t in (p13.get("reviewThreads") or {}).get("nodes") or [] if not t.get("isResolved")])
    if t12 != t13:
        diffs.append(f"UNRES_ALL {t12}->{t13}")
    if diffs:
        print(f"  {k} [{au}/{p13['headRefName']}] :: {' | '.join(diffs)}")

print("\n=== ALL NEW OPEN F0 PRs SINCE IT12 ===")
for k in sorted(set(m13) - set(m12)):
    p = m13[k]
    c, b, pe, s = parse_checks(p)
    au = (p.get("author") or {}).get("login")
    print(f"  {k} [{au}/{p['headRefName']}] {s} created={p['createdAt']} m={p['mergeable']}/{p['mergeStateStatus']} rd={p['reviewDecision']} chk={c} bad={b} pend={pe}")

print("\n=== ALL BAD CI ACROSS ALL 178 OPEN F0 PRs ===")
for k, p in sorted(m13.items()):
    c, b, pe, s = parse_checks(p)
    if b:
        au = (p.get("author") or {}).get("login")
        print(f"  {k} [{au}/{p['headRefName']}] {s} m={p['mergeable']} rd={p['reviewDecision']} bad={b}")

print("\n=== ALL CONFLICTING / UNKNOWN MERGEABILITY ACROSS ALL 178 OPEN F0 PRs ===")
for k, p in sorted(m13.items()):
    if p.get("mergeable") in ("CONFLICTING", "UNKNOWN") or p.get("mergeStateStatus") == "DIRTY":
        au = (p.get("author") or {}).get("login")
        print(f"  {k} [{au}/{p['headRefName']}] m={p['mergeable']}/{p['mergeStateStatus']} rd={p['reviewDecision']}")

print("\n=== ALL NEW REVIEWS OR COMMENTS >= 13:50Z ACROSS ALL OPEN F0 + WATCHED PRs ===")
seen = set()
for p in list(it13.get("open_f0_prs", [])) + list(it13.get("watched_prs", [])):
    k = f"{p['repo']}#{p['number']}"
    if k in seen:
        continue
    seen.add(k)
    au = (p.get("author") or {}).get("login")
    for r in (p.get("reviews") or {}).get("nodes") or []:
        if (r.get("submittedAt") or "") >= "2026-12-13T13:50:00Z":
            body = (r.get("body") or "").replace("\n", " ")[:140]
            print(f"  REV {k} [{au}] by={(r.get('author') or {}).get('login')} st={r.get('state')} at={r.get('submittedAt')} :: {body}")
    for c in (p.get("comments") or {}).get("nodes") or []:
        if (c.get("createdAt") or "") >= "2026-12-13T13:50:00Z":
            body = (c.get("body") or "").replace("\n", " ")[:140]
            print(f"  CMT {k} [{au}] by={(c.get('author') or {}).get('login')} at={c.get('createdAt')} :: {body}")
    for t in (p.get("reviewThreads") or {}).get("nodes") or []:
        for tc in (t.get("comments") or {}).get("nodes") or []:
            if (tc.get("createdAt") or "") >= "2026-12-13T13:50:00Z":
                body = (tc.get("body") or "").replace("\n", " ")[:140]
                print(f"  INLINE {k} [{au}] {t.get('path')}:{t.get('line')} res={t.get('isResolved')} by={(tc.get('author') or {}).get('login')} at={tc.get('createdAt')} :: {body}")

print("\n=== WATCHED PRs FULL STATUS ===")
for p in it13.get("watched_prs", []):
    c, b, pe, s = parse_checks(p)
    au = (p.get("author") or {}).get("login")
    print(f"  {p['repo']}#{p['number']} [{au}] {s} st={p['state']} m={p['mergeable']}/{p['mergeStateStatus']} rd={p['reviewDecision']} chk={c} bad={b} pend={pe}")
