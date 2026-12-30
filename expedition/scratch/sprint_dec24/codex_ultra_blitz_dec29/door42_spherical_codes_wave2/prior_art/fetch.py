"""Download immutable raw coordinate bodies. One connection, rate limited, resumable."""
import hashlib
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

import requests

BASE = Path(__file__).resolve().parent
DIMS = [*range(13, 21), *range(25, 33)]
URL = 'https://spherical-codes.org/coordinates/'

def queue():
    page = (BASE/'cohn.html').read_text()
    credits = {(int(d),int(n)):c.split(',')[0] for d,n,c in
               re.findall(r'href="/code/(\d+)/(\d+)">.*?</a></td><td>(.*?)</td></tr>',page)}
    choices = []
    for line in (BASE/'cohn.txt').read_text().splitlines():
        d,n,_,*poly = line.split(',')
        d,n = int(d),int(n)
        if d in DIMS and not poly and n <= 1024:
            by = credits[d,n]
            choices.append((d,n,by))
    for group in ('Crawford','Cohn','Jay',''):
        levels = []
        for d in DIMS:
            levels.append([(a,b) for a,b,c in choices if a==d and group in c
                           and b <= (int(sys.argv[1]) if group=='Crawford' else int(sys.argv[2]))])
        while any(levels):
            for level in levels:
                if level:
                    yield level.pop(0)

def main():
    session=requests.Session()
    session.headers['User-Agent']='SphericalCodeStudy/1.0 (academic coordinate comparison, single connection)'
    for d,n in queue():
        path=BASE/'seeds'/f'{d}-{n}.csv'
        if path.exists():
            continue
        url=URL+f'{d}/{n}'
        for attempt in range(3):
            try:
                resp=session.get(url,timeout=30)
                if resp.status_code == 429:
                    time.sleep(int(resp.headers.get('Retry-After','60')))
                    continue
                resp.raise_for_status()
                rows=resp.content.splitlines()
                if len(rows)!=n or any(row.count(b',')!=d-1 for row in rows):
                    raise ValueError(f'bad data at {url}')
                when=datetime.now(timezone.utc).isoformat()
                with (path.parent/'sources.tsv').open('a') as f:
                    print(when,resp.headers['Date'],hashlib.sha256(resp.content).hexdigest(),
                          path.name,url,sep='\t',file=f)
                tmp=path.with_suffix('.part')
                tmp.write_bytes(resp.content)
                tmp.rename(path)
                break
            except requests.RequestException as exc:
                print(exc,flush=True)
                time.sleep(4**attempt)
        time.sleep(.22)
if __name__=='__main__':
    main()
