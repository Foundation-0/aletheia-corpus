import concurrent.futures as cf, json, subprocess, pathlib, re, time
ROOT=pathlib.Path(__file__).parent
def api(path, paginate=False):
    cmd=['gh','api',path]
    if paginate: cmd+=['--paginate','--slurp']
    for i in range(3):
        p=subprocess.run(cmd,capture_output=True,text=True)
        if not p.returncode:
            d=json.loads(p.stdout)
            return [x for page in d for x in page] if paginate else d
        if i<2: time.sleep(2**i)
    return {'error':p.stderr.strip(),'endpoint':path}
def census(x):
    owner,r=x; name=r['name']; repo=f'{owner}/{name}'; dest=ROOT/owner/name; dest.mkdir(parents=True,exist_ok=True)
    if (dest/'census.json').exists(): return
    branches=api(f'repos/{repo}/branches?per_page=100',True)
    prs=api(f'repos/{repo}/pulls?state=open&per_page=100',True)
    if isinstance(prs,list):
        prs=[{k:p[k] for k in ('number','title','html_url','body','created_at','updated_at','draft','state')}|{'head':p['head']['sha'],'head_ref':p['head']['ref'],'base_ref':p['base']['ref'],'user':p['user']['login']} for p in prs]
    info={'repository':r,'branches':branches,'open_prs':prs}
    # Include all recent math, all Lean repos and broad research keyword match, including old math forks.
    lang=(r['primaryLanguage'] or {}).get('name','')
    math= lang in ('Lean','TeX') or bool(re.search(r'erdos|conjectur|mathemat|spectral|tiling|collatz|riemann|proof|algebra|quantum|hadamard|matrix|factor|pauli|contextuality|frontier|atlas|research|palomar|hoggar|optimization|permutation|conway|catalan|3-sat|quandle|simplex|lattice|capset|sa3|torus|schur|clifford|ultrametric|monodromia|apollonian|catalytic|formal|right2solve|humanlean|lts-',name+' '+(r['description'] or ''),re.I))
    if owner=='1337isnot1337' and r['pushedAt']>'2026-12-16T22:17:37Z': math=True
    info['math_or_recent']=math
    if math:
        default=(r['defaultBranchRef'] or {}).get('name')
        if default:
            head=next((b['commit']['sha'] for b in branches if b['name']==default),default) if isinstance(branches,list) else default
            info['head']=head
            n=50 if owner=='1337isnot1337' else 10
            commits=api(f'repos/{repo}/commits?sha={head}&per_page={n}')
            if isinstance(commits,list): commits=[{'sha':c['sha'],'date':c['commit']['committer']['date'],'message':c['commit']['message'],'url':c['html_url']} for c in commits]
            info['commits']=commits
            tree=api(f'repos/{repo}/git/trees/{head}?recursive=1')
            info['tree_meta']={k:v for k,v in tree.items() if k!='tree'}
            if 'tree' in tree:
                # Keep paths, sha and size for all tree entries.
                (dest/'tree.json').write_text(json.dumps(tree['tree'],separators=(',',':')))
                info['tree_count']=len(tree['tree'])
            if isinstance(branches,list):
                info['nondefault_activity']={}
                for b in branches:
                    if b['name']!=default:
                        sha=b['commit']['sha']; c=api(f'repos/{repo}/commits/{sha}')
                        info['nondefault_activity'][b['name']]={k:c[k] for k in ('sha','html_url','commit','files') if k in c} if 'error' not in c else c
    (dest/'census.json').write_text(json.dumps(info,indent=2))
    print(repo, 'branches',len(branches),'prs',len(prs),'math',math,flush=True)
items=[]
for owner in ('1337isnot1337','0thernes'):
    for r in json.loads((ROOT/(owner+'_repos.json')).read_text()):
        if not r['isPrivate']: items.append((owner,r))
# Interleave priority repos, then all remaining.
items.sort(key=lambda item:item[1]['pushedAt'],reverse=True)
with cf.ThreadPoolExecutor(max_workers=6) as ex:
    for f in cf.as_completed([ex.submit(census,x) for x in items]):
        try: f.result()
        except Exception as e: print('FAIL',repr(e),flush=True)
