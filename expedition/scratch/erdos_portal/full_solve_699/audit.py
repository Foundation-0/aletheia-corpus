"""Check local evidence, saved cross-checks, and source hygiene. No search."""
import ast
import json
import re
from pathlib import Path
from hashlib import sha256

ROOT=Path(__file__).resolve().parent
def require(c,detail):
    if not c:
        raise ValueError(detail)

def read(name):
    return (ROOT/name).read_text()

entry,=[r for r in json.loads(read('../FULL_SOLVE_CANDIDATES_RANKED.json')) if r['problem_number']==699]
raw=json.loads(read('../full_solve_live_evidence/extracted.json'))['699']
section=read('../FULL_SOLVE_CANDIDATES_RANKED.md').split('## 6. [#699]')[1].split('## 7.')[0]
require(entry['exact_statement']==raw['statement'] and raw['statement'] in section,'statement')
require(sorted(int(r['id']) for r in raw['posts'])==[2782,2791,2803,6082,6123,6379,7857,8023,8080,8092],'posts')
require({r['id']:r['comment_count'] for r in raw['claims']}=={'86':1,'141':2},'claims')
print('Three sources agree. Posts 10, claims 2, claim comments 3.')
for fn in ROOT.rglob('*.md'):
    for link in re.findall(r'\]\(([^()]+)\)',fn.read_text()):
        if '://' not in link:
            require((fn.parent/link.split('#')[0]).exists(),(fn,link))
for fn in ROOT.rglob('*.py'):
    for n in ast.walk(ast.parse(fn.read_text())):
        require(not isinstance(n,ast.Assert),(fn,'bare assertion'))
        if isinstance(n,ast.Constant):
            require(type(n.value).__name__ not in ('float','complex'),(fn,'floating literal'))
        if isinstance(n,ast.Name):
            require(n.id not in ('float','complex'),(fn,'inexact type'))
for fn in ROOT.rglob('*.cpp'):
    require(not re.search(r'\b(?:float|double|assert)\b|\d+\.\d+',fn.read_text()),fn)
require(not list(ROOT.rglob('__pycache__')) and not list(ROOT.rglob('*.pyc')),'cache')
require(not re.search(r'\b(?:sorry|admit|axiom)\b',read('lean/Reduction.lean')),'Lean source')
require(read('lean/lean.log').count('depends on axioms')==3,'Lean log')
print('Links, core source scans and Lean sublemma log PASS.')
require(read('controls/direct.log')==read('controls/legendre.log') and
        read('controls/direct.log').startswith('328350 '),'direct vs factorial')
for name in ['frontier/parity.log','approximation/parity.log','higher/controls.log',
             'higher/oracle.log','higher/primary.log','tail/parity.log']:
    path=ROOT/name
    for line in path.read_text().splitlines():
        if re.match(r'^[a-f0-9]{64}  ',line):
            expected,file=line.split('  ',1)
            require(sha256((path.parent/file).read_bytes()).hexdigest()==expected,(name,file))
primary=read('frontier/verify.log').splitlines()[1:]
other=read('frontier/independent.log').splitlines()
require([' '.join(x.split()[:2]+x.split()[3:]) for x in primary]==other,'row totals')
require(other[-1]=='TOTAL 2195781 7482 survivors=0','frontier')
require(read('cubic/parity.log').count(' PASS')==3,'cubic')
require('36/36' in read('higher/controls.log') and
        'negative_rejections 48' in read('gaps/independently.log'),'controls')
print('Saved cross-checks PASS. Negative controls 84/84.')

