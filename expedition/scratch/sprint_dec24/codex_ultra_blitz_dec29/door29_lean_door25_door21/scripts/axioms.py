#!/usr/bin/env python3
"""Create the stand-alone #print axioms script and check the saved output."""
if not __debug__:
    raise RuntimeError('Verification requires Python assertions to be enabled')
import pathlib, re, sys, collections
p=pathlib.Path.cwd()
files=sorted((p/'Door29').glob('*.lean'))+[p/'Door29.lean']
decls=[]
for f in files:
    frames=[]
    for ln in f.read_text().splitlines():
        if ln.startswith("namespace "):
            frames.append(ln.split()[1])
        if ln=="section" or ln.startswith("section "):
            frames.append('')
        if ln=="end" or ln.startswith("end "):
            frames.pop()
        m=re.match(r'^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+([^\s:{(]+)',ln)
        if m:decls.append('.'.join(s for s in frames+[m.group(1)] if s))
    assert not frames
assert len(set(decls))==len(decls)
audit=p/'Audit.lean'
out='import Door29\n\n'+'\n'.join('#print axioms '+a for a in decls)+'\n'
if len(sys.argv)==1:
    audit.write_text(out)
    print(len(decls),'named theorems')
else:
    assert audit.read_text()==out
    report=pathlib.Path(sys.argv[1]).read_text().replace('\n ', ' ')
    good={'propext','Classical.choice','Quot.sound'}
    rows=re.findall(r"'([^\s]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report)
    assert [k for k,_ in rows]==decls,(len(decls),len(rows),report[:256])
    used=collections.Counter()
    for k,a in rows:
        ids=set(a.split(', ')) if a else set()
        assert ids<=good,(k,ids-good)
        used[', '.join(sorted(ids)) or 'no axioms']+=1
    print(len(rows),'named theorems audited')
    for c,num in sorted(used.items()):print(num,c)
