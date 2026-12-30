"""Check the report, compile receipt and transcripts, then bundle the files in this directory."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
from fractions import Fraction as F
import os
import re
import json
import subprocess
import zipfile
import ast

os.chdir(Path(__file__).resolve().parent)
def check(ok,why):
    if not ok:raise ValueError(why)

for file in Path('.').glob('*.py'):
    tree=ast.parse(file.read_text())
    if not file.name.startswith('search_'):
        for t in ast.walk(tree):
            check(not isinstance(t,ast.Assert),'bare assertion')
            check(not (isinstance(t,ast.Constant) and type(t.value) is float),'inexact literal')
lean=Path('ManyBodyRdmCert.lean').read_bytes()
check(sha256(lean).hexdigest() in Path('lean_receipt.txt').read_text(),'Lean receipt')
check(not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe)\b',lean),'Lean source')
check(re.findall(rb'(?m)^import (.+)$',lean)==[b'Init'],'imports')
copies=[Path('verification'+str(i)+'.txt').read_bytes() for i in range(3)]
check(len(set(copies))==1,'mode receipts')
check(Path('R4.txt').read_text().count(sha256(copies[0]).hexdigest())==3,'transcript sha256')
records=json.loads(Path('receipts.json').read_text())
check(sha256(Path('receipts.json').read_bytes().strip()).hexdigest() in copies[0].decode(),'algebraic record digest')
check(Path('derivation.log').read_bytes()==b'\n'.join(copies[0].splitlines()[:-2])+b'\n','derivation')
report=next(Path('.').glob('*REPORT.md')).read_text()
check('@@' not in report,'template')
check(all(Path(k).exists() for k in re.findall(r'\]\(([a-zA-Z0-9_.]+)\)',report)),'links')
table=Path('brackets.tsv').read_text().splitlines()[1:]
check(len(table)==19,'table size')
for line in table:
    k,*entries=line.split('\t')
    l,u,width,ref,gap,ratio,lo,hi=map(F,entries)
    check(l<=lo<=hi<=u and u-l==width and ref-l==gap and l/ref==ratio,'exact table '+k)
    check([lo,hi]==list(map(F,records['energy'+k][:2])),'records '+k)
    check(u-hi<F(1,10**12) and lo-l<F(1,10**10),'outward rounding')
    if k.startswith('0@'):check(width<F(4,10**9),'free width')
ElementTree.parse('brackets.svg')
files=sorted(p for p in Path('.').iterdir() if p.is_file() and (p.suffix!='.log' or p.name.endswith('_search.log') or p.name in ('expansion.log','derivation.log','flux_parity.log'))
             and p.name not in ('SHA256SUMS','manybody-certificates.zip','checksum_check.txt'))
for f in files:
    if f.suffix in ('.md','.lean','.in','.py','.log','.txt'):
        check(('/'+'home'+'/') not in f.read_text(),'absolute path '+f.name)
Path('SHA256SUMS').write_text(''.join(sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n' for p in files))
receipt=subprocess.run(['sha256sum','-c','SHA256SUMS'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
check(receipt.returncode==0,'checksum mismatch')
Path('checksum_check.txt').write_bytes(receipt.stdout+b'RC=0\n')
with zipfile.ZipFile('manybody-certificates.zip','w',zipfile.ZIP_DEFLATED) as z:
    for p in files+[Path('SHA256SUMS'),Path('checksum_check.txt')]:z.write(p)
with zipfile.ZipFile('manybody-certificates.zip') as z:check(z.testzip() is None,'zip test')
print(len(files),'manifest entries. sha256sum -c SHA256SUMS RC=0. Archive tested.')
