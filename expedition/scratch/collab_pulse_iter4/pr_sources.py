from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from census import BASE, save, api
from collect_activity import CACHE
from extract import extract, EXTENSIONS

def capture(row):
    full, number, sha = row
    repo=full.split('/')[1]
    files=api(f'repos/{full}/pulls/{number}/files?per_page=100')
    save(f'pr_files/{full}/{number}.json',[{k:f[k] for k in ('filename','status','sha','additions','deletions','blob_url')} for f in files])
    paths={f['filename'] for f in files if f['status']!='removed' and Path(f['filename']).suffix.lower() in EXTENSIONS}
    if not paths:
        return
    git_dir=CACHE/f'{repo}.git'
    subprocess.run(['git','--git-dir',str(git_dir),'fetch','--quiet','--no-tags','--no-write-fetch-head',
                    'origin',f'refs/pull/{number}/head'],check=True)
    extract(repo,f'pr_{number}',sha,paths)

rows=[]
for p in Path('activity').glob('*/*.json'):
    full=f'{p.parent.name}/{p.stem}'
    row=next(r for r in BASE['collaborators'][p.parent.name]['repos'] if r['name']==p.stem)
    old={p[0]:p[2] for p in row['open_pr_details']}
    live=json.loads(Path(f'census/{full}.json').read_text())
    rows.extend((full,p['number'],p['head_sha']) for p in live['pulls'] if old.get(p['number'])!=p['head_sha'])
    if p.stem=='solved-conjectures':
        rows.extend((full, n, api(f'repos/{full}/pulls/{n}',False)['head']['sha']) for n in (2578,))
with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(capture,rows))
