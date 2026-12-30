import json
from pathlib import Path

root = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium')
files = {}
for n in (101, 102, 103):
    src = root / (f'pr102_snapshot/pr102_meta.json' if n == 102 else ('pr101_meta.json' if n == 101 else 'ship_work/live_pr103.json'))
    m = json.load(open(src))
    files[n] = set(f['path'] for f in m['files'])
    print(f'PR #{n} ({len(files[n])} files):', *sorted(files[n]), sep='\n  ')
print('COLLISION 101/103:', files[101] & files[103])
print('COLLISION 102/103:', files[102] & files[103])
print('COLLISION 101/102:', files[101] & files[102])
