"""Index the original HTML and plain table. --recheck fetches a new second snapshot."""
import csv
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from hashlib import sha256
import html
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
DIMS = (*range(13,21), *range(25,33))
SITE = 'https://spherical-codes.org/'
PAGES = {'cohn.html':SITE,'cohn.txt':SITE+'plain','rules.html':SITE+'upload-code',
         'sloane.html':'https://neilsloane.com/packings/',
         'crawford.md':'https://raw.githubusercontent.com/jrc-exp/spherical-codes-records/main/README.md'}
for key in ('18/96','19/102','25/55','25/72','27/59'):
    for what,suffix in (('code','html'),('coordinates','csv')):
        PAGES[key.replace('/','-')+'.'+suffix]=SITE+what+'/'+key

def retrieve(name,url):
    path=BASE/name
    subprocess.run(['curl','--max-time','35','--retry','3','--retry-all-errors','-fsSL',
                    '-D',str(path)+'.headers',url,'-o',str(path)],check=True)

def index():
    pages=dict(PAGES)
    if '--recheck' in sys.argv or (BASE/'latest.txt').exists():
        pages.update({'latest.html':SITE,'latest.txt':SITE+'plain'})
    if '--close' in sys.argv or (BASE/'closing.txt').exists():
        pages.update({'closing.html':SITE,'closing.txt':SITE+'plain'})
    with (BASE/'sources.csv').open('w') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('file','url','local_saved_utc','response_date_utc','bytes','sha256'))
        for name,url in pages.items():
            path=BASE/name
            if not path.exists() or (name.startswith('latest.') and '--recheck' in sys.argv) or (name.startswith('closing.') and '--close' in sys.argv):
                retrieve(name,url)
            data=path.read_bytes()
            recorded=datetime.fromtimestamp(path.stat().st_mtime,timezone.utc)
            date=re.findall(r'^date: (.*)$',Path(str(path)+'.headers').read_text(),re.I|re.M)[-1]
            writer.writerow((name,url,recorded.isoformat(),parsedate_to_datetime(date).isoformat(),
                             len(data),sha256(data).hexdigest()))

def parse(stem):
    table={}
    for line in (BASE/(stem+'.txt')).read_text().splitlines():
        a,b,t,*other=line.split(',')
        d,n=int(a),int(b)
        if d in DIMS:
            table[d,n]=[t,','.join(other)]
    found=set()
    for line in (BASE/(stem+'.html')).read_text().splitlines():
        match=re.search(r'<tr id="(\d+)-(\d+)">.*?/code/\d+/\d+">([0-9.]+)</a></td><td>(.*?)</td></tr>',line)
        if match and int(match[1]) in DIMS:
            key=(int(match[1]),int(match[2]))
            if key in found or table[key][0]!=match[3]:
                raise ValueError(('Table mismatch',key))
            credit=html.unescape(re.sub('<[^>]+>','',match[4].split('<br>')[0]))
            table[key].append(' '.join(credit.split()))
            found.add(key)
    if found!=table.keys():
        raise ValueError('Incomplete HTML table')
    return table

def main():
    index()
    table=parse('cohn')
    with (BASE/'benchmarks.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('d','N','source_N','token','polynomial','reference'))
        for d in DIMS:
            prev=2*d
            for a,n in sorted(table):
                if a==d:
                    for m in range(prev+1,n+1):
                        w.writerow((d,m,n,*table[a,n]))
                    prev=n
    print('Original rows',len(table))
    for stem in ('latest','closing'):
        if not (BASE/(stem+'.txt')).exists():
            continue
        newer=parse(stem)
        changed=[(k,table.get(k),newer.get(k)) for k in sorted(table.keys()|newer.keys())
                 if table.get(k)!=newer.get(k)]
        print(stem,'rows',len(newer),'changed',len(changed))
        for diff in changed:
            print(*diff)
if __name__=='__main__':
    main()
