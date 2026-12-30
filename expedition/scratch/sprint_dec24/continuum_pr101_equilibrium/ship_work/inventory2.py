import json, os, re

root = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot'
orgs = ['Foundation-0', 'aska-physical', 'siliconcordat', 'Moissanite-Labs', 'Proven-Commons', 'ahrazzle']
keys = ['continuum', 'gravity', 'physics0', 'definition', 'math0']
adj = re.compile(r'entropic|madelung|horizon|thermodyn|statistical|quantum|relativ|gravity|physics|entropy|proof|lean|exact-obstruction|verge|ground0|projectdxai-math', re.I)

print('=== ALL PUBLIC REPOS (counts) ===')
for org in orgs:
    rows = json.load(open(os.path.join(root, f'repos_{org}.json')))
    print(org, len(rows))
    if org in ('Foundation-0', 'Moissanite-Labs'):
        for r in rows:
            n = r['name'].lower()
            d = r.get('description') or ''
            if any(k in n for k in keys) or (org == 'Foundation-0' and adj.search(n) and 'ARCHIVED' not in d):
                print('  ', r['name'], '|', r['defaultBranchRef']['name'], '|', r['pushedAt'], '|', d[:110])

print()
print('=== OPEN PRs AND ISSUES ===')
for repo in ['gravity', 'physics0', 'definition', 'math0', 'continuum']:
    prs = json.load(open(os.path.join(root, f'open_prs_{repo}.json')))
    iss = json.load(open(os.path.join(root, f'open_issues_{repo}.json')))
    print(f'--- Foundation-0/{repo}: {len(prs)} open PRs, {len(iss)} open issues ---')
    for p in prs:
        print('  PR', p['number'], 'draft' if p['isDraft'] else 'ready', p['author']['login'], p['title'][:120], '|', p['url'])
    for i in iss:
        labs = ','.join(l['name'] for l in i['labels'])
        print('  ISSUE', i['number'], '['+labs+']', i['title'][:140], '|', i['url'])
