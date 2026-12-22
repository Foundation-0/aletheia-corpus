import json, urllib.request, urllib.parse, subprocess, datetime, re, concurrent.futures, os

OUT = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch'
token = subprocess.check_output(['gh','auth','token']).decode().strip()
wm_path = os.path.join(OUT,'fc_atlas_watermark.json')
wm = json.load(open(wm_path)) if os.path.exists(wm_path) else {}
BASE = wm.get('baseline','2026-12-18T14:00:00Z')
now = datetime.datetime.now(datetime.timezone.utc)
now_iso = now.strftime('%Y-%m-%dT%H:%M:%SZ')

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
KEYWORDS = ['bell','54767','touchard','fuss','catalan','supercongruence','600-cell','600 cell','h4','spherical design','kissing','leech','e8','lattice','banaszczyk','gaussian','schur','resistance','strassen','matrix multiplication','tensor rank','kerr','penrose','hawking','krawtchouk','delsarte','trifference','czerny','černý','fejer','féjer','riesz','farey','stern-brocot','stern brocot','dedekind','continued fraction','ramsey','hypergraph','transversal','kneser','discrete harmonic']

REPOS = {'fc':'google-deepmind/formal-conjectures','atlas':'facebookresearch/atlas-lean'}

def api(path):
    req = urllib.request.Request('https://api.github.com'+path,
        headers={'Authorization':'token '+token,'Accept':'application/vnd.github+json','User-Agent':'delta-sweep'})
    with urllib.request.urlopen(req, timeout=40) as r:
        return json.load(r)

def search_all(q, max_items, sort='updated', order='desc'):
    items=[]; total=None
    while len(items)<max_items:
        n=min(100,max_items-len(items))
        d=api('/search/issues?q='+urllib.parse.quote(q)+f'&sort={sort}&order={order}&per_page={n}&page={len(items)//100+1}')
        total=d['total_count']; items+=d['items']
        if len(d['items'])<n: break
    return items[:max_items], total

def kw_hits(text):
    t=text.lower()
    return [k for k in KEYWORDS if k in t]

def target_hits(text):
    return sorted({int(m) for m in re.findall(r'#(\d+)', text) if int(m) in TARGETS})

report = {'baseline':BASE,'generated':now_iso,'repos':{}}
alerts=[]; high_signal=[]

for key, repo in REPOS.items():
    R = {'repo':repo}
    # 1. commits on main since baseline
    commits = api(f'/repos/{repo}/commits?sha=main&since={BASE}&per_page=40')
    def detail(c):
        try:
            d = api(f"/repos/{repo}/commits/{c['sha']}")
            c['files']=[f['filename'] for f in d.get('files',[])]
        except Exception:
            c['files']=[]
        return c
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
        commits = list(ex.map(detail, commits))
    R['commits']=[{'sha':c['sha'][:12],'author':(c['commit']['author'] or {}).get('name'),'date':c['commit']['author']['date'],'message':c['commit']['message'].split('\n')[0],'files':c['files']} for c in commits]
    R['latest_main_sha']=commits[0]['sha'] if commits else wm.get('repos',{}).get(key,{}).get('latest_main_sha')
    # 2. merged PRs since baseline
    merged, mtotal = search_all(f'repo:{repo} is:pr is:merged merged:>={BASE}', 40)
    def pfiles(pr):
        try:
            d=api(f"/repos/{repo}/pulls/{pr['number']}")
            pr['files']=[f['filename'] for f in d.get('files',[])]
        except Exception:
            pr['files']=[]
        return pr
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
        merged = list(ex.map(pfiles, merged))
    R['merged_prs']=[{'number':p['number'],'title':p['title'],'author':(p.get('user') or {}).get('login'),'merged_at':p.get('pull_request',{}).get('merged_at'),'labels':[l['name'] for l in p.get('labels',[])],'files':p.get('files',[])} for p in merged]
    R['latest_merged_pr']=max([p['number'] for p in merged], default=wm.get('repos',{}).get(key,{}).get('latest_merged_pr'))
    # 3. open PRs updated since baseline + total open count
    maxopen = 100 if key=='fc' else 200
    openups, _ = search_all(f'repo:{repo} is:pr is:open updated:>={BASE}', maxopen)
    _, total_open = search_all(f'repo:{repo} is:pr is:open', 1)
    R['open_updated']=[{'number':p['number'],'title':p['title'],'author':(p.get('user') or {}).get('login'),'updated_at':p['updated_at'],'created_at':p['created_at'],'labels':[l['name'] for l in p.get('labels',[])],'body':(p.get('body') or '')[:2000]} for p in openups]
    R['total_open_prs']=total_open
    R['latest_open_pr']=max([p['number'] for p in openups], default=wm.get('repos',{}).get(key,{}).get('latest_open_pr'))
    R['prev_total_open']=wm.get('repos',{}).get(key,{}).get('total_open_prs')
    # 4. scanning
    for c in R['commits']:
        text=c['message']+' '+' '.join(c['files'])
        th=target_hits(text); kh=kw_hits(text)
        if th: alerts.append(f"{key} commit {c['sha']} touches target #{th}: {c['message']}")
        if kh: high_signal.append(f"{key} commit {c['sha']} [{c['date']}] kw={kh}: {c['message']} (files: {', '.join(c['files'][:5])})")
    for p in R['merged_prs']:
        text=p['title']+' '+' '.join(p['files'])
        th=target_hits(text) or ({p['number']} & TARGETS and [p['number']] or [])
        kh=kw_hits(text)
        if th: alerts.append(f"{key} MERGED PR #{p['number']} touches target: {p['title']}")
        if kh or p['number'] in TARGETS: high_signal.append(f"{key} MERGED PR #{p['number']} [{p['merged_at']}] kw={kh}: {p['title']}")
    for p in R['open_updated']:
        text=p['title']+' '+p['body']
        th=target_hits(text) or ([p['number']] if p['number'] in TARGETS else [])
        kh=kw_hits(text)
        if th: alerts.append(f"{key} OPEN PR #{p['number']} touches target: {p['title']}")
        if kh or p['number'] in TARGETS: high_signal.append(f"{key} OPEN PR #{p['number']} [{p['updated_at']}] kw={kh}: {p['title']}")
    R['timestamp']=now_iso
    report['repos'][key]=R

# watermark
newwm = {'baseline':BASE,'generated':now_iso,'repos':{},'note':'total_open_prs = true open PR count via search API (type:pr state:open)'}
for key,R in report['repos'].items():
    newwm['repos'][key]={'repo':R['repo'],'latest_main_sha':R['latest_main_sha'],'latest_merged_pr':R['latest_merged_pr'],'latest_open_pr':R['latest_open_pr'],'total_open_prs':R['total_open_prs'],'timestamp':now_iso}
json.dump(newwm, open(wm_path,'w'), indent=2)

# report md
lines=[f"# Delta Report — generated {now_iso} (baseline {BASE})",""]
for key,R in report['repos'].items():
    lines+= [f"## {R['repo']}", f"- New commits on main since baseline: **{len(R['commits'])}** (latest SHA { (R['latest_main_sha'] or '')[:12] })",
             f"- Newly merged PRs: **{len(R['merged_prs'])}**", f"- Open PRs updated since baseline: **{len(R['open_updated'])}** (showing up to {100 if key=='fc' else 200})",
             f"- Total open PRs: **{R['total_open_prs']}** (prev {R['prev_total_open']}, delta {R['total_open_prs']-(R['prev_total_open'] or 0):+d})",""]
    lines+= ["### New commits"]+[f"- `{c['sha']}` {c['date']} {c['author']}: {c['message']}" for c in R['commits']] or ["- none"]
    lines+= ["","### Newly merged PRs"]+[f"- #{p['number']} {p['merged_at']} {p['author']}: {p['title']}" for p in R['merged_prs']] or ["- none"]
    lines+= ["","### Open PRs updated since baseline (top 40 shown)"]+[f"- #{p['number']} upd {p['updated_at']} {p['author']}: {p['title']}" for p in R['open_updated'][:40]] or ["- none"]
    lines+= [""]
lines+= ["## COLLISION ALERTS (target issues touched)"]+(alerts or ["- none"])+["","## High-signal keyword hits"]+(high_signal or ["- none"])+[""]
open(os.path.join(OUT,'LATEST_DELTA_REPORT.md'),'w').write('\n'.join(lines))

# summary
s=[f"# Delta Summary — {now_iso} (baseline {BASE})",""]
for key,R in report['repos'].items():
    s.append(f"**{R['repo']}**: {len(R['commits'])} new commits, {len(R['merged_prs'])} newly merged PRs, {len(R['open_updated'])} open PRs updated since baseline, total open PRs {R['total_open_prs']} ({R['total_open_prs']-(R['prev_total_open'] or 0):+d} vs prev)")
s+= ["",f"**Collision Alerts: {len(alerts)}**"]+(alerts or ["- none"])+["","## Top high-signal items"]+(high_signal[:10] or ["- none"])+["",f"Next-sweep watermark: {now_iso}; latest main SHAs fc={(report['repos']['fc']['latest_main_sha'] or '')[:12]} atlas={(report['repos']['atlas']['latest_main_sha'] or '')[:12]}"]
open(os.path.join(OUT,'LATEST_DELTA_SUMMARY.md'),'w').write('\n'.join(s))

print(json.dumps({'now':now_iso,'per_repo':{k:{'commits':len(v['commits']),'merged':len(v['merged_prs']),'open_updated':len(v['open_updated']),'total_open':v['total_open_prs'],'prev_open':v['prev_total_open'],'latest_sha':(v['latest_main_sha'] or '')[:12]} for k,v in report['repos'].items()},'alerts':alerts,'high_signal_count':len(high_signal),'high_signal_top':high_signal[:10]}, indent=2))
