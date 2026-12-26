import concurrent.futures, json, pathlib, re, subprocess, urllib.parse
from collections import defaultdict
D=pathlib.Path(__file__).parent
files=[D.parent/f'MATH0_ERDOS_TRACKER_{x}.md' for x in ('ISSUE','SOURCE_INDEX','REVISION_INDEX')]
patterns={
'internal':r'LPI-|SOP[-_]?\d|STRIKE-|EXP-|CS-|P698|P702|\bO08\b|\bO10\b|Probe |AUDIT-|Wave |K-(?:0[6-9]|1[0-5])|KG-',
'host':r'/home/|/Users/|\.gemini/|expedition/',
'model':r'Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Savant|Aletheia|Co-Authored-By',
'secret':r'(?i)(?:gh[pousr]_[a-z0-9]{20,}|github_pat_[a-z0-9_]{20,}|sk-(?:proj-)?[a-z0-9_-]{20,}|AKIA[A-Z0-9]{16}|AIza[0-9A-Za-z_-]{35}|xox[baprs]-[A-Za-z0-9-]{10,}|-----BEGIN [A-Z ]*PRIVATE KEY-----|(?:password|passwd|client_secret|api[_-]?key|access[_-]?token|authorization)\s*[:=]\s*["\x27]?[a-z0-9_./+\-]{12,})',
}
texts=[p.read_text() for p in files]
for p,s in zip(files,texts):
    assert len(s.encode())<65536,(p,len(s.encode()))
    for k,pat in patterns.items():
        matches=list(re.finditer(pat,s,re.I))
        assert not matches,(p.name,k,len(matches),[m.group(0)[:40] for m in matches[:5]] if k!='secret' else '')
    defs=set(re.findall(r'^\[(r\d+)\]: ',s,re.M))
    refs=set(re.findall(r'\]\[(r\d+)\]',s))
    assert refs<=defs,(p.name,refs-defs)
urls=set(re.findall(r'https://github\.com/[^\s)>\]]+','\n'.join(texts)))
def api(endpoint):
    p=subprocess.run(['gh','api',endpoint],text=True,capture_output=True)
    if p.returncode:raise RuntimeError(f'{endpoint}: {p.stderr.splitlines()[0]}')
    return json.loads(p.stdout)
repos=defaultdict(list)
for url in urls:
    p=urllib.parse.urlsplit(url)
    seg=urllib.parse.unquote(p.path).strip('/').split('/')
    assert len(seg)>=2 and all(seg[:2]),url
    repo='/'.join(seg[:2]);repos[repo].append((url,seg[2:]))
def pub(repo):
    r=api('repos/'+repo)
    assert r['private'] is False,repo
    return repo
def safe(f,t):
    try:return f(t)
    except Exception as e:return 'ERROR '+str(e)
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as e:
    pubres=list(e.map(lambda r:safe(pub,r),repos))
errs=[r for r in pubres if r.startswith('ERROR')]
assert not errs,errs
print('public repositories',len(repos),flush=True)
# Batch all blob paths by exact ref. Git tree reads validate every cited path.
trees=defaultdict(list);tasks=[]
for repo,links in repos.items():
    for url,seg in links:
        if not seg:continue
        kind=seg[0]
        if kind=='blob':
            ref,path=seg[1],'/'.join(seg[2:])
            trees[(repo,ref)].append((url,path))
        elif kind=='tree':
            branch='/'.join(seg[1:])
            tasks.append((url,f'repos/{repo}/branches/{urllib.parse.quote(branch,safe="")}'))
        elif kind=='pull': tasks.append((url,f'repos/{repo}/pulls/{seg[1]}'))
        elif kind=='issues': tasks.append((url,f'repos/{repo}/issues/{seg[1]}'))
        elif kind=='commit': tasks.append((url,f'repos/{repo}/commits/{seg[1]}'))
        elif kind=='actions' and seg[1]=='runs':tasks.append((url,f'repos/{repo}/actions/runs/{seg[2]}'))
        else:raise ValueError((url,seg))
def tree_check(t):
    (repo,ref),paths=t
    x=api(f'repos/{repo}/git/trees/{urllib.parse.quote(ref,safe="")}?recursive=1')
    available={v['path'] for v in x['tree']}
    missing=[u for u,p in paths if p not in available]
    if missing and x.get('truncated'):
        for u,path in paths:
            if u in missing:
                api(f'repos/{repo}/contents/{urllib.parse.quote(path,safe="/")}?ref={urllib.parse.quote(ref,safe="")}')
        missing=[]
    if missing: raise ValueError(missing)
    return len(paths)
def item_check(t):
    u,ep=t
    api(ep)
    return u
with concurrent.futures.ThreadPoolExecutor(max_workers=10) as e:
    ts=list(e.map(lambda t:safe(tree_check,t),trees.items()))
    its=list(e.map(lambda t:safe(item_check,t),tasks))
errs=[str(x) for x in ts+its if isinstance(x,str) and x.startswith('ERROR')]
if errs:
    print('\n'.join(errs),flush=True)
    raise SystemExit(1)
print('HYGIENE=PASS internal=0 host=0 model=0 secret=0',flush=True)
print('GITHUB_LINKS_VERIFIED='+str(len(urls)),flush=True)
print('BLOB_PATHS='+str(sum(ts)),flush=True)
print('PUBLIC_REPOSITORIES='+str(len(repos)),flush=True)
(D/'hygiene_result.json').write_text(json.dumps({'HYGIENE':'PASS','GITHUB_LINKS_VERIFIED':len(urls),'PUBLIC_REPOSITORIES':sorted(repos),'PYCACHE':0}))
