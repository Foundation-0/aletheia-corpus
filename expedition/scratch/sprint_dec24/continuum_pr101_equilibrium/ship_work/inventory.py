import json, os, re

root = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot'
orgs = ['Foundation-0', 'aska-physical', 'siliconcordat', 'Moissanite-Labs', 'Proven-Commons', 'ahrazzle']
pat = re.compile(r'continuum|gravity|physics0|definition|math0|physic|math|entropic|madelung|horizon|entropy|definition|network|thermodyn|quantum|relativ|field|proof|lean', re.I)
allrows = []
for org in orgs:
    rows = json.load(open(os.path.join(root, f'repos_{org}.json')))
    print(f'=== {org}: {len(rows)} public repos ===')
    for r in rows:
        d = r.get('description') or ''
        if pat.search(r['name']) or pat.search(d):
            print(f"  {r['name']:45s} | {r['defaultBranchRef']['name'] if r['defaultBranchRef'] else '?':25s} | {r['pushedAt']} | {d[:95]}")
            allrows.append((org, r))
print('TOTAL MATCHING', len(allrows))
# exact target list
keys = ['continuum', 'gravity', 'physics0', 'definition', 'math0']
print('=== EXACT KEY MATCHES ===')
for org, r in allrows:
    if any(k in r['name'].lower() for k in keys):
        print(org, r['name'], r['url'], r['defaultBranchRef']['name'] if r['defaultBranchRef'] else '?', r['pushedAt'], '|', (r['description'] or '')[:140])
