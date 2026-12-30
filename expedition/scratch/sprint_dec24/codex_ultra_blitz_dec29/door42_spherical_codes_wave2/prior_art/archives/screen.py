"""Adapted from Door 33 prior_art/literature/screen.py. Offline comparison of historical decimal tokens with the Cohn pin.

Use python -I -B screen.py in any directory. This checks bibliographic data only.
The paper's metadata 'cos' was produced numerically and is not a certificate.
"""
from bisect import bisect_left
from collections import Counter
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path

DIR = Path(__file__).resolve().parent
DIMS = (*range(13, 21), *range(25, 33))


def main():
    with (DIR / 'sources.csv').open(encoding='utf-8', newline='') as f:
        for row in csv.DictReader(f):
            if not row['file_if_included']:
                continue
            data = (DIR / row['file_if_included']).read_bytes()
            if row['file_if_included'].endswith('.gz'):
                data = gzip.decompress(data)
            if len(data) != int(row['bytes']) or sha256(data).hexdigest() != row['sha256']:
                raise ValueError('source mismatch at ' + row['url'])
    cohn = {d: {} for d in DIMS}
    with (DIR.parent / 'cohn.txt').open(encoding='utf-8') as f:
        for line in f:
            d, n, t, *_ = line.strip().split(',')
            d, n = int(d), int(n)
            if d in cohn:
                cohn[d][n] = Fraction(t)
    by_size = {d: sorted(cohn[d]) for d in DIMS}
    rows = {}
    with gzip.open(DIR / 'vahteristo-combined.json.gz', 'rt', encoding='utf-8') as f:
        for item in json.load(f, parse_float=str):
            d, n = item['D'], item['N']
            if d in cohn:
                if (d, n) in rows:
                    raise ValueError('duplicate comparison')
                rows[d, n] = Fraction(item['cos'])
    if set(rows) != {(d, n) for d in DIMS for n in range(2*d + 1, 1025)}:
        raise ValueError('coverage mismatch')
    compare('Vahteristo', cohn, by_size, rows)
    for name, file, dim_key, size_key, score_key in (
        ('Canli', 'canli.tsv', 'd', 'n', 'uploaded_max_cos'),
        ('Kremer', 'kremer-20261209.tsv', 'dim', 'count', 'certified_upper'),
    ):
        rows = {}
        with (DIR / file).open(encoding='utf-8', newline='') as f:
            for item in csv.DictReader(f, delimiter='\t'):
                d, n = int(item[dim_key]), int(item[size_key])
                if d in cohn:
                    if (d, n) in rows or not 2*d < n <= 1024:
                        raise ValueError('invalid ledger row')
                    rows[d, n] = Fraction(item[score_key])
        compare(name, cohn, by_size, rows)


def compare(name, cohn, by_size, rows):
    for d in DIMS:
        bins = Counter()
        count = 0
        best = None
        for n in reversed(range(2*d + 1, 1025)):
            key = by_size[d][bisect_left(by_size[d], n)]
            if (d, n) in rows:
                count += 1
                best = rows[d, n] if best is None else min(best, rows[d, n])
            if best is None:
                continue
            gap = cohn[d][key] - best
            if gap >= Fraction(1, 10**12):
                bins['one_unit_or_more'] += 1
                print('Review prior result', d, n, key, best)
            elif gap > 0:
                bins['within_one_unit'] += 1
            else:
                bins['at_or_above'] += 1
        print(name, d, count, sum(bins.values()), bins['one_unit_or_more'], bins['within_one_unit'], bins['at_or_above'])


if __name__ == '__main__':
    main()
