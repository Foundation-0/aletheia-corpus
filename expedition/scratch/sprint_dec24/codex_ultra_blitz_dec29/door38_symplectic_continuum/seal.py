"""Validate study records and package them with internal and external SHA-256 lists."""
import ast
import csv
from hashlib import sha256
from html.parser import HTMLParser
import math
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

stem = "DOOR38_SYMPLECTIC_CONTINUUM_REPORT"
package = Path("DOOR38_ARTIFACTS.zip")


def check(condition, name):
    if not condition:
        raise ValueError(name)


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = set()
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "href" in a:
            self.links.add(a["href"])
        if "id" in a:
            self.ids.add(a["id"])


def validate():
    for p in Path('.').glob('*.py'):
        syntax = ast.parse(p.read_text())
        check(not any(isinstance(x, ast.Assert) for x in ast.walk(syntax)), p)
    parser = Links()
    parser.feed(Path(stem+'.html').read_text())
    for link in parser.links:
        if link.startswith('#'):
            check(link[1:] in parser.ids, link)
        elif not link.startswith('https://'):
            check(Path(link).is_file(),link)
    counts = dict(kepler=99, eccentric=44, lift=6, refine=2, repeats=30, solar=46,
                  spin=60, spin_extended=3, nls=57, nls_resolution=36, convergence=60,
                  entropy=1818, ensemble=15, avf=24)
    for file, n in counts.items():
        with open(file+'.csv',encoding='utf8') as f:
            rows=list(csv.DictReader(f))
        check(len(rows)==n, file)
        for r in rows:
            check(None not in r and None not in r.values(), file)
            if 'ms' in r:
                check(0<float(r['ms'])<math.inf, file)
            if 'done' in r:
                check(0<int(r['steps_per_orbit']) and 0<int(r['observations']), file)
                t = float(r['us_per_orbit'])
                if r['done']==r['nominal']:
                    check(math.isclose(t*int(r['nominal']),float(r['ms'])*1000,rel_tol=1e-6),file)
                else:
                    check(math.isnan(t),file)
            if 'max_rel_H' in r:
                check(0<=abs(float(r['final_rel_H']))<=float(r['max_rel_H'])*(1+1e-9)
                      if 'final_rel_H' in r else float(r['max_rel_H'])<1e-11,file)
            if file=='spin_extended':
                check(float(r['binary64_eps'])<1,'extended Casimir')
            if file=='ensemble' and r['leg']=='echo' and r['h']=='0.320':
                check(int(r['in_initial_cell_0.005'])==(256 if r['method']=='FG4' else 0),file)
    check(Path(stem+'.md').read_text().count('### Kepler 0.')==3,'report')
    print('Validated',sum(counts.values()),'CSV rows, local links and source syntax')


def line(p):
    return sha256(p.read_bytes()).hexdigest()+'  '+p.as_posix()+'\n'


if __name__=='__main__':
    validate()
    files=sorted([p for p in Path('.').iterdir()
                  if p.suffix in ('.py','.md','.csv','.svg','.h','.c','.sh','.html','.txt')]
                 +list(Path('receipts').glob('*.txt')))
    manifest=''.join(line(p) for p in files)
    with ZipFile(package,'w') as z:
        for p in files+[Path('SHA256SUMS')]:
            entry=ZipInfo(p.as_posix())
            entry.external_attr=(0o100755 if p.suffix=='.sh' else 0o100644)<<16
            z.writestr(entry,manifest.encode() if p.name=='SHA256SUMS' else p.read_bytes(),
                       compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(package) as z:
        check(z.testzip() is None,'archive CRC')
        check(z.read('SHA256SUMS').decode()==manifest,'archive manifest')
        for p in files:
            check(z.read(p.as_posix())==p.read_bytes(),p)
    Path('SHA256SUMS').write_text(manifest+line(package))
    print('Packaged',len(files),'study files and the internal manifest')
