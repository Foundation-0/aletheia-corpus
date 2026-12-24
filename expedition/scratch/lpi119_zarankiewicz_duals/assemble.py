#!/usr/bin/env python3
"""Assemble CERT.json and MIN_SUPPORT_WITNESSES.json.gz from search output (complete lines only)."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import glob
import gzip
import io
import json
import runpy
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
up = json.loads((here / 'upstream_dual_certificates.json').read_bytes())
done = {}
for f in sorted(glob.glob(str(here / 't0.jsonl')) + glob.glob(str(here / 'part_*.jsonl'))):
    for line in open(f):
        if not line.endswith('\n'):
            continue
        r = json.loads(line)
        done[r['case']] = r
mins, wits = [], []
for n in sorted(done):
    r = done[n]
    rec = up[n - 1]
    rdeg = sorted(set(rec['rows']))
    cdeg = sorted(set(rec['columns']))
    mins.append({'case': n, 'y': [[k, v] for k, v in enumerate(r['y']) if v]})
    fam = []
    for w in r['witnesses']:
        x = sorted([('R' if s == 0 else 'C'), (rdeg if s == 0 else cdeg)[i], h, num] for s, i, h, num in w['x'])
        fam.append({'drop': w['drop'], 'den': w['den'], 'x': x})
    wits.append({'case': n, 'witnesses': fam})
raw = json.dumps(wits, separators=(',', ':'), sort_keys=True).encode()
wb = raw + b'\n'
(out / 'MIN_SUPPORT_WITNESSES.json').write_bytes(wb)
(out / 'dual_certificates.json').write_bytes((here / 'upstream_dual_certificates.json').read_bytes())
cert = {
    'schema': 'zarankiewicz-13x15-farkas-v1',
    'source': {
        'repository': 'https://github.com/JENW1N/zarankiewicz-13x15-certificates',
        'commit': '10385847932cd2b61e25cb4e7d039633d108455b',
        'file': 'computational-proof-v1/dual_certificates.json',
        'sha256': '7c5d0b49bce7cfd35e2c672b280f977dae8279fe2c91ff59c97e3134c6a38413',
        'license': 'CC BY 4.0',
        'paper': 'Howe, Huffman, Kohlmeyer, Kruer, z(13,15;3,4) = 114, Hexagon 2611.00319v1',
    },
    'convention': ('Rows of A in order alpha (distinct row degrees, increasing), beta (distinct column '
                   'degrees, increasing), gamma (row-major). Row type h of degree d: column e_alpha(d) + '
                   'sum_j h_j e_gamma(d,j). Column type g of degree e: column e_beta(e) - sum_i g_i '
                   'e_gamma(i,e). b = (row-class counts, column-class counts, 0). Certificate: y free, '
                   'y^T A >= 0, y^T b < 0. y is stored sparse as [flat index, value].'),
    'witness_sha256': sha256(wb).hexdigest(),
    'minimum_support': mins,
    'summary': {},
}
(out / 'CERT.json').write_text(json.dumps(cert, separators=(',', ':')) + '\n')
ver = runpy.run_path(str(out / 'verify_zarankiewicz_farkas.py'))
summary = ver['run']((out / 'dual_certificates.json').read_bytes(), cert, wb)
cert['summary'] = summary
(out / 'CERT.json').write_text(json.dumps(cert, separators=(',', ':')) + '\n')
print(json.dumps(summary), len(raw), len(wb))
