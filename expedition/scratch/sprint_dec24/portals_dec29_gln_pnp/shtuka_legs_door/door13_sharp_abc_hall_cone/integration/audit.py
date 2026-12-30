"""Verify positive builds, declared theorem coverage, and the expected negative control."""
from pathlib import Path
import hashlib
import re

here=Path(__file__).resolve().parent
build=here/'.build'
modules='SharpApplication Computability RealHall SharpAudit StockAudit Digit'.split()

def check(p,description):
    if not p:
        raise ValueError(description)

def audit(lines,expected):
    for line,req in zip(lines,expected,strict=True):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",line)
        check(m and (m[1]==req or m[1].endswith('.'+req)),(req,line))
        if m[2]:
            check(set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice','choice'},line)

def matches(src,log):
    names=re.findall(r'^#print axioms (\S+)$',src,re.M)
    lines=log.read_text().splitlines()
    audit(lines,names)
    local=re.findall(r'^theorem (\w+)',src,re.M)
    check([x.split('.')[-1] for x in names[:len(local)]]==local,log.name)
    return len(local),lines

for group,num in [('lib',1),('sharp',15),('upstream',8),('book',5)]:
    transcript=(here/(group+'.log')).read_text()
    passed=re.findall(r'^(\S+) RC=0$',transcript,re.M)
    check(len(set(passed))==num,group)
    for name in passed:
        check((build/(name+'.olean')).is_file(),name)
        log=(build/(name.split('/')[-1]+'.log')).read_text()
        check(not re.search(r'error:|sorryAx|declaration uses .*sorry',log),name)
    print(group, len(passed),'positive builds RC=0')
print(next(l for l in (here/'upstream.log').read_text().splitlines() if l.startswith('Lean (version')))
check("environment already contains 'WittVanishing.HasSmallInterpolants'" in
      (build/'rejected.log').read_text(),'negative control')
print('Stock + sharp double import rejected as expected')
core=(build/'SharpEffectiveABCHall.lean').read_bytes()
check(core==(here.parent/'SharpEffectiveABCHall.lean').read_bytes(),'core mismatch')
n,lines=matches(core.decode(),build/'core.log')
print('Core identical,',n,'theorems recompiled, SHA256',hashlib.sha256(core).hexdigest())
count=total=0
for name in modules:
    src=(here/(name+'.lean')).read_text()
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b',src),name)
    check((build/(name+'.olean')).is_file(),name)
    num,lines=matches(src,build/(name+'.log'))
    print(name,'RC=0, new theorems',num,'audited',len(lines))
    count+=num
    total+=len(lines)
    print(*lines,sep='\n')
print('Total additional theorems',count,'and',total-count,'other audits')
book=(build/'Book.log').read_text().splitlines()
audit(book,['HilbertBook.Book.cone']*2)
print(book[-1])
print('PASS standard axioms only')
