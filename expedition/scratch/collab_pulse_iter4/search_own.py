from census import USERS, BASE, api, save
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlencode

authors = ('ahrazzle', 'orda-aska', '43therean')
stamp = BASE['snapshot_utc']
def matching(pair):
    owner, author = pair
    _, _, since = stamp.partition('T')
    query = f'is:pr is:public user:{owner} author:{author} updated:>={stamp[:10]}'
    endpoint = 'search/issues?' + urlencode({'q':query,'per_page':100})
    import subprocess, json, time
    for i in range(3):
        proc = subprocess.run(['gh','api','--paginate','--slurp',endpoint],capture_output=True,text=True)
        if not proc.returncode:
            pages=json.loads(proc.stdout)
            if pages[0]['total_count'] > 1000 or any(page['incomplete_results'] for page in pages):
                raise RuntimeError(f'unbounded/incomplete {query}')
            rows=[{'repo':r['repository_url'].split('/repos/')[1], 'pr':r['number'], 'author':author,
                   'updated_at':r['updated_at'], 'state':r['state']} for p in pages for r in p['items']]
            return rows
        time.sleep(3 * (i+1))
    raise RuntimeError(proc.stderr)

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        rows=[r for dataset in pool.map(matching,[(u,a) for u in USERS for a in authors]) for r in dataset]
    save('our_pr_search.json', rows)
    print('matched PRs by owner and updated time:',len(rows))
