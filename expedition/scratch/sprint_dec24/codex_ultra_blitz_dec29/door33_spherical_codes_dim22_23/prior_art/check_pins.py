"""Check cached public sources and compare the two Cohn snapshots offline."""
import csv
import re
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

BASE = Path(__file__).resolve().parent


def audit(data, digest):
    if sha256(data).hexdigest()!=digest:
        raise ValueError('source mismatch')


def snapshot(prefix):
    records = {}
    for s in (BASE/(prefix+'.txt')).read_text().splitlines():
        d,n,t,*rest = s.split(',')
        if 21<=int(d)<=24:
            records[int(d),int(n)] = t
    html = (BASE/(prefix+'.html')).read_text()
    parsed = {(int(d),int(n)):t for d,n,t in re.findall(r'href="/code/(2[1-4])/(\d+)">([.0-9]+)</a>',html)}
    if records!=parsed:
        raise ValueError('HTML and plain snapshot mismatch')
    return records


def main():
    with (BASE/'cohn_sources.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            audit((BASE/row['file']).read_bytes(),row['sha256'])
    for path in (BASE/'families').glob('*.metadata'):
        audit(path.with_suffix('.csv').read_bytes(),path.read_text().splitlines()[2].split()[0])
    seeds = (BASE/'seeds/sources.tsv').read_text().splitlines()
    for row in seeds:
        stamp,digest,name,url = row.split('\t')
        audit((BASE/'seeds'/name).read_bytes(),digest)
    a,b = snapshot('cohn'),snapshot('recheck')
    print(f'Coordinate files checked: {len(seeds)} seeds and two family references')
    for key in sorted(set(a)|set(b)):
        if a.get(key)!=b.get(key):
            print('Changed benchmark',key,a.get(key),b.get(key))
    with (BASE.parent/'comparisons.csv').open(newline='') as file:
        items = list(csv.DictReader(file))
    for row in items:
        d,n = int(row['d']),int(row['n'])
        for pin in a,b:
            p = min((Fraction(t),k) for (e,k),t in pin.items() if e==d and k>=n)
            if p!=(Fraction(row['cohn_t']),int(row['source_n'])):
                raise ValueError('benchmark changed for '+row['file'])
    print('PASS unchanged comparisons',len(items))


if __name__=='__main__':
    main()
