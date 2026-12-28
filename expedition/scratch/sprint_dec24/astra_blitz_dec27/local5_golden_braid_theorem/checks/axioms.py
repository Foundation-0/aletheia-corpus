from pathlib import Path
import re, hashlib
s=Path('deliverable/lean/Golden.lean').read_text()
names=re.findall(r'^#print axioms (\S+)$',s,re.M)
out=Path('checks/build.log').read_text().replace('_private.Golden.0.','')
if re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe)\b',s): raise SystemExit('unexpected source construct')
if re.findall(r'^import .*',s,re.M)!=['import Init']: raise SystemExit('imports')
if len(set(names))!=93 or len(re.findall(r'^(?:private )?theorem ',s,re.M))!=93: raise SystemExit('count')
if any(out.count("'"+n+"' ")!=1 for n in names):raise SystemExit('axiom names')
if not all(line.endswith(('does not depend on any axioms','depends on axioms: [propext]','depends on axioms: [propext, Classical.choice, Quot.sound]')) for line in out.splitlines() if 'axioms' in line):raise SystemExit('axioms')
for b in ('checks/build.log','checks/replay.log'):
    if 'rc 0 peak child' not in Path(b).read_text():raise SystemExit('nonzero return')
print("PASS Init only, declarations and axiom lists 93/93")
for p in [Path('checks/original-build/build/lib/lean/Golden.olean'),Path('checks/rebuild/.lake/build/lib/lean/Golden.olean')]:
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
