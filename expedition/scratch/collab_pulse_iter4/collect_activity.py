from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import subprocess
from census import api, BASE, save, USERS

CACHE = Path('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/collab-pulse-iter4')
ACTORS = {'ahrazzle', 'orda-aska', '43therean'}
STAMP = BASE['snapshot_utc']

def git(repo, *args):
    return subprocess.check_output(['git', '--git-dir', str(CACHE / (repo + '.git')), *args]).decode('utf-8')

def revisions():
    for owner in USERS:
        for row in BASE['collaborators'][owner]['repos']:
            repo = row['name']
            census = json.loads(Path(f'census/{owner}/{repo}.json').read_text())
            refs = census['branches']
            old_refs = row['non_default_branches'] | ({row['default_branch']: row['head_sha']} if row['head_sha'] else {})
            changed = {ref:sha for ref,sha in refs.items() if sha != old_refs.get(ref)}
            if not changed:
                continue
            range_data={}
            for ref, sha in changed.items():
                old = old_refs.get(ref)
                if old is None:
                    shas = git(repo,'rev-list',sha,'--not',*sorted(set(old_refs.values()))).splitlines()
                else:
                    shas = git(repo,'rev-list',f'{old}..{sha}').splitlines()
                range_data[ref] = {'before':old, 'after':sha, 'commits':shas}
            scope = git(repo,'log','--format=%H%x09%P%x09%cI%x09%s',*changed.values(),
                        '--not',*value_set(old_refs)).splitlines()
            save(f'activity/{owner}/{repo}.json', {'refs':range_data,'unique_new':[
                 dict(zip(('sha','parents','committer_at','subject'),line.split('\t',3))) for line in scope]})

def value_set(d):
    return sorted(set(d.values()))

def threads():
    public = {f'{u}/{r["name"]}' for u in USERS for r in BASE['collaborators'][u]['repos']}
    prs = {(r['repo'], r['pr']) for r in json.loads(Path('our_pr_search.json').read_text())
           if r['repo'] in public and r['updated_at'] >= STAMP}
    for full in public:
        owner, name = full.split('/')
        row = next(r for r in BASE['collaborators'][owner]['repos'] if r['name']==name)
        live = json.loads(Path(f'census/{full}.json').read_text())
        prs.update((full, p['number']) for p in live['pulls'] if p['author'] in ACTORS)
        prs.update((full, p[0]) for p in row['open_pr_details'] if p[1] in ACTORS)
    prs.add(('mgpai22/math',1))
    def collect(key):
        full, n = key
        endpoints={'discussion':f'issues/{n}/comments', 'reviews':f'pulls/{n}/reviews', 'inline':f'pulls/{n}/comments'}
        data={typ:api(f'repos/{full}/{suffix}?per_page=100') for typ,suffix in endpoints.items()}
        pull=api(f'repos/{full}/pulls/{n}',False)
        data['pull']={k:pull[k] for k in ('number','state','created_at','updated_at','merged_at','closed_at','html_url','title','body')}
        data['pull'].update(author=pull['user']['login'],head_sha=pull['head']['sha'],base_sha=pull['base']['sha'],
                            merged_by=(pull.get('merged_by') or {}).get('login'))
        save(f'threads/{full}/{n}.json',data)
    with ThreadPoolExecutor(max_workers=6) as pool:
        work = {pool.submit(collect,k):k for k in sorted(prs)}
        errors=[]
        for i,future in enumerate(as_completed(work),1):
            try:
                future.result()
            except Exception as e:
                errors.append([work[future],str(e)])
            if i % 20 == 0:
                print(f'{i}/{len(prs)} threads',flush=True)
        save('thread_errors.json',errors)
        if errors:
            raise RuntimeError(errors)

if __name__ == '__main__':
    import sys
    {'git':revisions,'threads':threads}[sys.argv[1]]()
