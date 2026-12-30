import json, os, re

root = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium'
m = json.load(open(os.path.join(root, 'pr102_snapshot/pr102_meta.json')))
print('TITLE:', m['title'])
print('STATE:', m['state'], 'DRAFT:', m['isDraft'], 'BASE:', m['baseRefName'], 'HEAD:', m['headRefName'])
print('URL:', m['url'])
print('=== BODY ===')
print(m['body'])
print('=== COMMENTS ===')
for c in m['comments']:
    print('---', c['author']['login'], c['createdAt'], c['url'])
    print(c['body'])
print('=== COMMITS ===')
for c in m['commits']:
    print(c['oid'][:12], c['messageHeadline'])
print('=== CI UNIQUE ===')
seen = set()
for c in m['statusCheckRollup']:
    key = (c.get('name'), c.get('status'), c.get('conclusion'))
    if key not in seen:
        seen.add(key)
        print(key)

# Split diff into per-file full contents
diff = open(os.path.join(root, 'pr102_snapshot/pr102.diff')).read()
out = os.path.join(root, 'pr102_snapshot/files')
os.makedirs(out, exist_ok=True)
parts = re.split(r'(?=^diff --git )', diff, flags=re.M)
for p in parts:
    if not p.startswith('diff --git '):
        continue
    path = re.search(r'^diff --git a/(\S+) b/(\S+)', p, re.M).group(2)
    safe = path.replace('/', '__')
    open(os.path.join(out, safe), 'w').write(p)
    print('DIFF FILE:', path, len(p), '->', safe)
