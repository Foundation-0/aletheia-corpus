import json, subprocess, datetime, re, os
D='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch'
wm=json.load(open(D+'/fc_atlas_watermark.json'))
base=wm.get('baseline','2026-12-18T14:00:00Z')
now=datetime.datetime.now(datetime.timezone.utc)
TARGETS={151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS=['bell','54767','touchard','fuss','catalan','supercongru','600-cell','h_4','spherical design','kissing','leech','e8','lattice','banaszczyk','gaussian','schur','resistance','strassen','tensor rank','matrix multiplication','kerr','penrose','hawking','krawtchouk','delsarte','trifference','cerny','fejer','farey','stern','brocot','dedekind','continued fraction','ramsey','hypergraph','kneser']
def gh(endpoint,extra=''):
    r=subprocess.run(['gh','api',endpoint]+extra.split(),capture_output=True,text=True)
    if r.returncode!=0: return {'__error__':r.stderr[:300]}
    return json.loads(r.stdout)
def commits(repo):
    out=[]
    for page in (1,2):
        data=gh(f'repos/{repo}/commits?per_page=100&page={page}')
        if isinstance(data,dict): break
        for c in data:
            ts=c['commit']['author']['date']
            if ts<=base: return out
            msg=c['commit']['message'].split('\n')[0]
            files=[]
            try:
                det=gh(f"repos/{repo}/commits/{c['sha']}")
                files=[f['filename'] for f in det.get('files',[])]
            except Exception: pass
            out.append({'sha':c['sha'][:12],'author':c['commit']['author']['name'],'ts':ts,'msg':msg,'files':files[:8]})
    return out
def prs(repo,state,n):
    out=[]
    data=gh(f' repos/{repo}/pulls?state={state}&per_page={n}&sort=updated&direction=desc'.strip())
    if isinstance(data,dict): return [],data
    for p in data:
        out.append({'num':p['number'],'title':p['title'],'author':p['user']['login'],'created':p['created_at'],'updated':p['updated_at'],'merged_at':p.get('merged_at'),'labels':[l['name'] for l in p.get('labels',[])],'state':p['state']})
    return out,None
def scan(item,text_extra=''):
    blob=(item.get('msg','')+' '+item.get('title','')+' '+' '.join(item.get('files',[]))+' '+text_extra).lower()
    hits=[t for t in TARGETS if re.search(rf'\b(issue |conjecture |#{t}\b|conjectures/{t}\b)',blob)]
    # simpler: check #num patterns
    hits=set()
    for m in re.finditer(r'#(\d+)',blob):
        if int(m.group(1)) in TARGETS: hits.add(int(m.group(1)))
    for t in TARGETS:
        if re.search(rf'conjecture[s]?[/ ]+{t}\b',blob): hits.add(t)
    pillars=[p for p in PILLARS if p in blob]
    return sorted(hits),pillars
report={'baseline':base,'generated':now.isoformat(),'repos':{}}
alerts=[]; high=[]
for key,repo,openN in [('fc','google-deepmind/formal-conjectures',100),('atlas','facebookresearch/atlas-lean',200)]:
    R={}
    cm=commits(repo)
    R['new_commits']=cm
    # merged PRs: search API
    merged=gh(f'search/issues?q=repo:{repo}+is:pr+is:merged+updated:>={base}&sort=updated&order=desc&per_page=40')
    mlist=merged.get('items',[]) if isinstance(merged,dict) else []
    R['merged_prs']=[{'num':i['number'],'title':i['title'],'author':i['user']['login'],'updated':i['updated_at'],'labels':[l['name'] for l in i.get('labels',[])]} for i in mlist]
    opened=gh(f'search/issues?q=repo:{repo}+is:pr+is:open+created:>={base}&sort=created&order=desc&per_page=100')
    olist=opened.get('items',[]) if isinstance(opened,dict) else []
    R['new_open_prs']=[{'num':i['number'],'title':i['title'],'author':i['user']['login'],'created':i['created_at'],'labels':[l['name'] for l in i.get('labels',[])]} for i in olist]
    opps,_=prs(repo,'open',openN)
    R['open_pr_sample_count']=len(opps)
    R['open_pr_newest']=opps[:5]
    repo_info=gh(f'repos/{repo}')
    R['open_issues_total']=repo_info.get('open_issues_count')
    # high signal scan
    for c in cm:
        h,p=scan(c,' '.join(c['files']))
        if h or p:
            high.append({'repo':key,'type':'commit','ref':c['sha'],'msg':c['msg'],'targets':h,'pillars':p})
            if h: alerts.append({'repo':key,'type':'commit','ref':c['sha'],'targets':h,'msg':c['msg']})
    for pr in R['merged_prs']+R['new_open_prs']:
        h,p=scan(pr)
        if h or p:
            high.append({'repo':key,'type':'merged' if pr in R['merged_prs'] else 'open_pr','ref':pr['num'],'title':pr['title'],'targets':h,'pillars':p})
            if h: alerts.append({'repo':key,'type':'pr','ref':pr['num'],'targets':h,'title':pr['title']})
    report['repos'][key]=R
report['alerts']=alerts
report['high_signal']=high
json.dump(report,open(D+'/delta_raw.json','w'),indent=1)
# watermark update
latest_main={}
for key,repo in [('fc','google-deepmind/formal-conjectures'),('atlas','facebookresearch/atlas-lean')]:
    br=gh(f'repos/{repo}/branches/main')
    latest_main[key]=br.get('commit',{}).get('sha')
w={'baseline':base,'generated':now.strftime('%Y-%m-%dT%H:%M:%SZ'),'repos':{
 'fc':{'repo':'google-deepmind/formal-conjectures','latest_main_sha':latest_main['fc'],'latest_merged_pr':report['repos']['fc']['merged_prs'][0]['num'] if report['repos']['fc']['merged_prs'] else wm['repos']['fc']['latest_merged_pr'],'latest_open_pr':max([p['num'] for p in report['repos']['fc']['open_pr_sample']] if False else [p['number'] for p in gh('repos/google-deepmind/formal-conjectures/pulls?state=open&per_page=1&sort=created&direction=desc')]),'total_open_prs':report['repos']['fc'].get('open_issues_total'),'timestamp':now.strftime('%Y-%m-%dT%H:%M:%SZ')},
 'atlas':{'repo':'facebookresearch/atlas-lean','latest_main_sha':latest_main['atlas'],'latest_merged_pr':report['repos']['atlas']['merged_prs'][0]['num'] if report['repos']['atlas']['merged_prs'] else wm['repos']['atlas']['latest_merged_pr'],'latest_open_pr':max([p['number'] for p in gh('repos/facebookresearch/atlas-lean/pulls?state=open&per_page=1&sort=created&direction=desc')]),'total_open_prs':report['repos']['atlas'].get('open_issues_total'),'timestamp':now.strftime('%Y-%m-%dT%H:%M:%SZ')}}}
json.dump(w,open(D+'/fc_atlas_watermark.json','w'),indent=2)
print('ALERTS:',json.dumps(alerts))
print('counts fc: commits',len(report['repos']['fc']['new_commits']),'merged',len(report['repos']['fc']['merged_prs']),'newopen',len(report['repos']['fc']['new_open_prs']))
print('counts atlas: commits',len(report['repos']['atlas']['new_commits']),'merged',len(report['repos']['atlas']['merged_prs']),'newopen',len(report['repos']['atlas']['new_open_prs']))
print('high signal items:',len(high))
