import re, pathlib
p=pathlib.Path('Golden.lean')
s=p.read_text().split('-- Axiom audit')[0].rstrip()
ns=[]
t=[]
for line in s.splitlines():
    if line.startswith('namespace '): ns.append(line.split()[1])
    if line.startswith('end '): ns.pop()
    a=re.match(r'(?:private )?theorem ([^ (]+)',line)
    if a: t.append('.'.join(ns+[a[1]]))
assert ns==['Golden']
p.write_text(s+'\n\n-- Axiom audit\nend Golden\n'+''.join('#print axioms '+n+'\n' for n in t))
print(len(t))
