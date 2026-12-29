import json, glob
for f in sorted(glob.glob('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/api_*.json')):
    d = json.load(open(f))
    print('==', f.split('/')[-1], type(d).__name__, len(d) if isinstance(d, (list, dict)) else '')
    if isinstance(d, list) and d and isinstance(d[0], dict):
        print('  keys:', list(d[0].keys())[:20])
    if 'branches' in f: print('  branches:', [x.get('name') for x in d])
    if 'pulls' in f: print('  pulls:', [(x.get('number'), x.get('state'), x.get('title')) for x in d])
    if 'issues' in f: print('  issues:', [(x.get('number'), x.get('state'), x.get('title')) for x in d])
    if 'releases' in f: print('  releases:', [(x.get('tag_name'), x.get('name'), x.get('published_at')) for x in d])
    if 'contributors' in f: print('  contributors:', [(x.get('login'), x.get('contributions')) for x in d])
    if 'commits' in f: print('  commits:', len(d), 'first:', d[0]['sha'][:12], d[0]['commit']['message'].splitlines()[0][:100], 'last:', d[-1]['sha'][:12])
    if 'languages' in f: print('  langs:', d)
    if 'org_repos' in f or 'user_repos' in f:
        print('  repos:', [(x['name'], x['private'], x.get('language'), x.get('pushed_at')) for x in d])
    if 'org_members' in f: print('  members:', d)
