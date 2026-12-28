from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json, jsonschema, re, csv
r=Path('ASTRA_LOCAL36_RECEIPT.md').read_text()
if len(r.splitlines())>35:raise ValueError('receipt length')
for filename in ['deliverable/SHA256SUMS','deliverable.tar.gz','challenge-codes.zip']:
    if sha256(Path(filename).read_bytes()).hexdigest() not in r:raise ValueError(filename)
for link in re.findall(r'\]\(([^)]*)\)',r):
    if not link.startswith('https://') and not Path(link).is_file():raise ValueError(link)
check=jsonschema.Draft202012Validator(json.loads(Path('work/end-schema.json').read_bytes()))
with ZipFile('challenge-codes.zip') as arc:
    for item in arc.namelist():
        a=json.loads(arc.read(item))
        check.validate(a)
        if a['provenance']['authors']!=['Anonymous']:raise ValueError(item)
        print('valid',item)
with open('deliverable/results/comparison.csv')as stream:
    rows=list(csv.DictReader(stream))
for row in rows:
    n,k,d,w,prior,gain=map(int,(row[key]for key in ('n','k','d','w','prior_sums','strict_gain')))
    if f'| [[{n},{k},{d}]] | {w} | {prior} | +{gain} | {k*d*d/n:.4f}'.rstrip('0').rstrip('.')+' |' not in r:raise ValueError(n)
print('Receipt scores, gains, links and SHA-256 digests verified')
