"""Join the coordinate download ledger with the table and initial solve logs."""
import csv
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
with (ROOT/'prior_art/benchmarks.csv').open(encoding='utf-8',newline='') as file:
    table = {(r['d'],r['N']):r for r in csv.DictReader(file) if r['N']==r['source_N']}
log = {}
for name in ('sweep','final'):
    for line in (ROOT/f'search/{name}.log').read_text().splitlines():
        key,k,*rest = line.split()
        if k=='0':
            if key in log:
                raise ValueError('duplicate first pass')
            log[key]=name
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['d','N','token','reference','saved_utc','server_date','sha256','file','url','first_pass'])
for line in (ROOT/'prior_art/seeds/sources.tsv').read_text().splitlines():
    when,date,h,path,url = line.split('\t')
    key = path.removesuffix('.csv')
    d,n = key.split('-')
    source = table[d,n]
    out.writerow([d,n,source['token'],source['reference'],when,date,h,path,url,log.pop(key)])
if log:
    raise ValueError('unidentified source')
