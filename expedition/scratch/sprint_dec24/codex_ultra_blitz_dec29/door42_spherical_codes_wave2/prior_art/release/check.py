"""Separate last-minute freshness check, run offline unless --fetch is specified."""
import csv
from datetime import datetime, timezone
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if '--fetch' in sys.argv:
    for name,url in (('index.html','https://spherical-codes.org/'),
                     ('plain.txt','https://spherical-codes.org/plain')):
        path = HERE/name
        subprocess.run(['curl','-fsSL','--retry','2','--max-time','30','-D',str(path)+'.headers',
                        url,'-o',str(path)],check=True)
        pin = (url,datetime.now(timezone.utc).isoformat(),sha256(path.read_bytes()).hexdigest())
        (HERE/(name+'.pin')).write_text(' '.join(pin)+'\n')
for name in ('index.html','plain.txt'):
    pin = (HERE/(name+'.pin')).read_text().split()
    if sha256((HERE/name).read_bytes()).hexdigest()!=pin[2]:
        raise ValueError('digest drift')
    print(name,*pin)
dims = (*range(13,21),*range(25,33))
web = {(int(d),int(n)):v for d,n,v in re.findall(r'href="/code/(\d+)/(\d+)">([0-9.]+)</a></td>',
        (HERE/'index.html').read_text()) if int(d) in dims}
txt = {(int(d),int(n)):v for d,n,v,*_ in [s.split(',') for s in
        (HERE/'plain.txt').read_text().splitlines()] if int(d) in dims}
if web!=txt:
    raise ValueError('HTML and plain text disagree')
print('Explicit rows',len(web))
by_dim = {d:sorted((n,Fraction(v)) for (k,n),v in txt.items() if k==d) for d in dims}
with (ROOT/'comparisons.csv').open(encoding='utf-8') as f:
    results = list(csv.DictReader(f))
for row in results:
    d,n = int(row['d']),int(row['N'])
    t,m = min((v,k) for k,v in by_dim[d] if k>=n)
    if t!=Fraction(row['cohn']) or m!=int(row['source_N']) or t<=Fraction(row['new_ceiling']):
        raise ValueError((d,n,t,m))
print('PASS unchanged source sizes and decimals for all',len(results),'strict decreases')
