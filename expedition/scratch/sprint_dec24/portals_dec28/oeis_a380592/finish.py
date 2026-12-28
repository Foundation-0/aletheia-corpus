from pathlib import Path
import runpy

root = Path('deliverable')
check = runpy.run_path(str(root / 'tests/check.py'))
rows = check['parse'](Path('evidence/new12.txt').read_text(), 12)
value = sum(rows.values())
checks = runpy.run_path(str(root / 'src' / 'rotations.py'))['checks']
for p,s,a in checks(12):
    check['equal'](a%p,rows[s]%p,(p,s))
for line in Path('evidence/slow12.txt').read_text().splitlines():
    n,s,v=map(int,line.split())
    check['equal'](rows[s],v,'scalar partial count')
with (root / 'receipts' / '12.txt').open('w') as fp:
    for s in sorted(rows):
        print(12,s,rows[s],file=fp)
    print(12,'all',value,file=fp)
p = root / 'RESULTS.md'
header = p.read_text().split('| 12 |',1)[0]
p.write_text(header + f'| 12 | {value} | Computed |\n'+Path('evidence/methods.md').read_text())
print('a(12)', value, 'bits', value.bit_length(), 'moduli', [value%p for p in (2,3,5,7,11)])
