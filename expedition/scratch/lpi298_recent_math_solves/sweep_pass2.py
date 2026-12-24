#!/usr/bin/env python3
import json, os, re, subprocess, sys, urllib.request, urllib.parse, datetime

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/raw2"
os.makedirs(OUT, exist_ok=True)

def run(cmd, timeout=25):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.stdout, p.stderr, p.returncode
    except Exception as e:
        return "", str(e), -1

def gh(path, timeout=25):
    out, err, rc = run(["gh", "api", path], timeout=timeout)
    if rc != 0:
        return {"_error": err.strip()[:300]}
    try:
        return json.loads(out)
    except Exception:
        return {"_error": out[:300]}

def curl(url, timeout=20):
    out, err, rc = run(["curl", "-sL", "--max-time", str(timeout), "-A", "Mozilla/5.0 research-sweep", url], timeout=timeout+5)
    return out

# 1. Dedup baseline
portal = open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md", errors="ignore").read()
tail_lines = "\n".join(portal.splitlines()[-1500:])
delta = open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md", errors="ignore").read()
base = tail_lines + "\n" + delta

dedup_urls = set(u.rstrip(").,;:'\"`\\").lower() for u in re.findall(r'https?://[^\s)\]>`,;"\']+', base))
dedup_arxiv = set(re.findall(r'(?:arxiv[./]|arXiv:)(\d{4}\.\d{4,5})', base, re.I))
dedup_repos = set(m.lower() for m in re.findall(r'github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)', base))
dedup_erdos = set(re.findall(r'#(\d{2,5})', base))

print("DEDUP baseline: urls=%d arxiv=%d repos=%d erdos=%d" % (
    len(dedup_urls), len(dedup_arxiv), len(dedup_repos), len(dedup_erdos)))
json.dump({"urls": sorted(dedup_urls), "arxiv": sorted(dedup_arxiv), "repos": sorted(dedup_repos),
           "erdos": sorted(dedup_erdos)}, open(OUT+"/dedup_baseline.json", "w"), indent=1)

# 2. GitHub repo searches
searches = {
 "gh_erdos_lean": "search/repositories?q=erdos+lean+pushed:>2026-12-15&sort=updated&per_page=25",
 "gh_conjecture_lean4": "search/repositories?q=conjecture+solved+lean4+pushed:>2026-12-15&sort=updated&per_page=25",
 "gh_formalized_conj": "search/repositories?q=formalized+proof+conjecture+pushed:>2026-12-15&sort=updated&per_page=25",
}
for k, q in searches.items():
    r = gh(q)
    json.dump(r, open(f"{OUT}/{k}.json", "w"))
    items = r.get("items", []) if isinstance(r, dict) else []
    print(f"== {k}: {len(items)} repos")
    for it in items:
        full = it.get("full_name","")
        flag = "DUP" if full.lower() in dedup_repos else "NEW"
        print(f"  [{flag}] {full} pushed={it.get('pushed_at')} stars={it.get('stargazers_count')} :: {(it.get('description') or '')[:110]}")

# 3. Trackers / authors
for name, path in {
  "teorth_commits": "repos/teorth/erdosproblems/commits?per_page=15",
  "teorth_pulls": "repos/teorth/erdosproblems/pulls?state=all&per_page=15",
  "openai_math_commits": "repos/openai/math/commits?per_page=15",
}.items():
    r = gh(path)
    json.dump(r, open(f"{OUT}/{name}.json", "w"))
    if isinstance(r, list):
        print(f"== {name}: {len(r)} entries")
        for c in r[:15]:
            if isinstance(c, dict) and "commit" in c:
                print("  commit", c.get("sha","")[:10], (c.get("commit",{}).get("message","") or "").split("\n")[0][:100], c.get("commit",{}).get("author",{}).get("date"))
            elif isinstance(c, dict):
                print("  PR", c.get("number"), c.get("state"), (c.get("title") or "")[:100], c.get("updated_at"))
    else:
        print(f"== {name}: ERROR {str(r)[:160]}")

for user in ["Harmonic-Math","borisalexeev","YaelDillies","lsernau","0thernes","dawncx0825"]:
    r = gh(f"users/{user}/repos?sort=pushed&per_page=5")
    json.dump(r, open(f"{OUT}/user_{user}.json", "w"))
    if isinstance(r, list):
        print(f"== user {user}: {len(r)}")
        for it in r:
            full = it.get("full_name","")
            flag = "DUP" if full.lower() in dedup_repos else "NEW"
            print(f"  [{flag}] {full} pushed={it.get('pushed_at')} :: {(it.get('description') or '')[:90]}")
    else:
        print(f"== user {user}: ERROR {str(r)[:140]}")

# 4. arXiv API
q = ('(cat:math.NT OR cat:math.CO OR cat:math.AG OR cat:math.GR OR cat:math.CA OR cat:math.MG) AND '
     '(abs:conjecture OR abs:Erdos OR abs:Erdos OR abs:disprove OR abs:counterexample OR abs:resolution) AND '
     'submittedDate:[202612140000 TO 202612222359]')
url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({
    "search_query": q, "start": 0, "max_results": 40, "sortBy": "submittedDate", "sortOrder": "descending"})
xml = curl(url, timeout=25)
open(OUT+"/arxiv.xml", "w").write(xml)
entries = re.findall(r'<entry>(.*?)</entry>', xml, re.S)
print(f"== arxiv: {len(entries)} entries (xml {len(xml)} bytes)")
for e in entries:
    idm = re.search(r'<id>([^<]+)</id>', e)
    ti = re.search(r'<title>(.*?)</title>', e, re.S)
    pub = re.search(r'<published>([^<]+)</published>', e)
    if not idm or not ti: continue
    aid = re.search(r'(\d{4}\.\d{4,5})', idm.group(1))
    aid = aid.group(1) if aid else idm.group(1)
    flag = "DUP" if aid in dedup_arxiv else "NEW"
    print(f"  [{flag}] {aid} {pub.group(1)[:10] if pub else ''} :: {' '.join(ti.group(1).split())[:115]}")

# 5. Web / RSS
for name, u in {
 "erdos_changes": "https://erdosproblems.com/changes",
 "erdos_forum": "https://erdosproblems.com/forum",
 "erdos_ai_problems": "https://erdosproblems.ai/problems",
 "tao_feed": "https://terrytao.wordpress.com/feed/",
 "deixiv": "https://deixiv.org/",
}.items():
    body = curl(u, timeout=15)
    open(f"{OUT}/{name}.txt", "w").write(body)
    print(f"== web {name}: {len(body)} bytes; title={(re.search(r'<title[^>]*>(.*?)</title>', body, re.S|re.I).group(1).strip()[:100] if re.search(r'<title', body, re.I) else body[:80].replace(chr(10),' '))}")
