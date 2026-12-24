import concurrent.futures
import datetime
import json
import pathlib
import subprocess
import time

ROOT = pathlib.Path('.')
BASE = json.loads(pathlib.Path('../../cartography/collaborator_portals_state.json').read_text())
USERS = ('1337isnot1337', 'mgpai22')

def utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

def api(endpoint, paginated=True):
    options = ['--paginate', '--slurp'] if paginated else []
    for attempt in range(3):
        result = subprocess.run(['gh', 'api', *options, endpoint], capture_output=True, text=True)
        if not result.returncode:
            data = json.loads(result.stdout)
            return [row for page in data for row in page] if paginated else data
        if 'HTTP 409' in result.stderr and ('/branches?' in endpoint or '/commits?' in endpoint):
            return []
        time.sleep(2 ** attempt)
    raise RuntimeError(f'{endpoint}: {result.stderr.strip()}')

def save(path, data):
    path = ROOT / path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')

def repo_census(row):
    full = row['full_name']
    branch_time = utc()
    branches = api(f'repos/{full}/branches?per_page=100')
    pr_time = utc()
    pulls = api(f'repos/{full}/pulls?state=open&per_page=100')
    save(f'census/{full}.json', {'branches_observed': branch_time, 'prs_observed': pr_time,
         'branches': {b['name']:b['commit']['sha'] for b in branches},
         'pulls': [{k:p[k] for k in ('number','created_at','updated_at','title','html_url')} |
                   {'author':p['user']['login'], 'head_sha':p['head']['sha'], 'head_ref':p['head']['ref'],
                    'base_ref':p['base']['ref']} for p in pulls]})
    return full

if __name__ == '__main__':
    rows = [row for user in USERS for row in json.loads(pathlib.Path(f'repos_{user}.json').read_text())
            if not row['private']]
    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
        jobs = {pool.submit(repo_census,row):row['full_name'] for row in rows}
        errors = []
        for i, job in enumerate(concurrent.futures.as_completed(jobs), 1):
            try:
                job.result()
            except Exception as e:
                errors.append(str(e))
                print(e, flush=True)
            if i % 25 == 0:
                print(f'{i}/{len(rows)}', flush=True)
    save('census_errors.json', errors)
    if errors:
        raise SystemExit(1)
