"""Export the nonredundant rational directions in Cohn's comma-separated format."""
import csv
import json
import re
from html import unescape
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent


def data():
    html = (ROOT/'prior_art/cohn.html').read_text()
    credits = {}
    for d,n,notes in re.findall(r'<tr id="(2[1234])-(\d+)">.*?</a></td><td>(.*?)</td></tr>',html):
        credit = unescape(re.sub('<[^>]*>','',notes.split('</td><td>')[-1].split('<br>')[0])).split('2026')[0].rstrip(' ,')
        credits[int(d),int(n)] = credit
    items = []
    for file in sorted((ROOT/'codes').glob('*.json')):
        record = json.loads(file.read_bytes())
        record['filename'] = file.name
        record['credit'] = credits.get((record['d'],record['cohn_n']),'')
        items.append(record)
    for x in items:
        if x['ticks']<=0:
            x['export'] = False
            continue
        x['export'] = not any(y['d']==x['d'] and y['n']>x['n'] and y['ceiling']<=x['ceiling']
                              for y in items)
    return items


def export():
    items = data()
    with ZipFile(ROOT/'review_integer_directions.zip','w') as arc, (ROOT/'comparisons.csv').open('w',newline='') as out:
        wr = csv.writer(out,lineterminator='\n')
        wr.writerow('d n family source_n cohn_t lower_30 upper_30 t2_num t2_den ceil_12 gained_units below_token export max_i max_j ties file reference'.split())
        for x in items:
            d,n = x['d'],x['n']
            wr.writerow([d,n,x['family'],x['cohn_n'],x['cohn'],*x['interval'],*x['t2'],
                         x['ceiling'],x['ticks'],x['below_decimal'],x['export'],*x['pair'],
                         x['multiplicity'],x['filename'],f"https://spherical-codes.org/code/{d}/{x['cohn_n']}"])
            if x['export']:
                if x['weights']!=[1]*d:
                    raise ValueError('non-Cartesian input')
                text=''.join(','.join(map(str,r))+'\n' for r in x['rows'])
                arc.writestr(ZipInfo(f'{d}-{n}.csv'),text,compress_type=ZIP_DEFLATED,compresslevel=7)


if __name__=='__main__':
    export()
