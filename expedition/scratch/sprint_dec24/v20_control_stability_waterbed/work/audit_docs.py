"""Every `name` (`File.lean:N`) in the documents must point at the line that declares it; every kind must exist."""
import re,sys
from pathlib import Path
D=Path('.'); n=0
for t in D.glob('*.md'):
    x=t.read_text()
    for name,f,i in re.findall(r'`([\w.]+)` \(`([\w/]+\.lean):(\d+)`\)',x):
        l=(D/'lean/ControlWaterbed'/f).read_text().split('\n')[int(i)-1]
        if not re.search(r'theorem ([\w.]+\.)?'+re.escape(name.split('.')[-1])+r'(?![\w.])',l): raise SystemExit((name,f,i,l))
        n+=1
    left=re.findall(r'\{\{.*?\}\}|\[\[[a-z]+\]\]',x)
    if left: raise SystemExit(left)
print(n,'locations correct')
