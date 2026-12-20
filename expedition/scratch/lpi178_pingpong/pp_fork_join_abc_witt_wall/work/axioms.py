import re
from pathlib import Path
print("import WittWall")
for f in sorted(Path('.').glob('WittWall*.lean'))+sorted(Path('WittWall').glob('*.lean')):
 s=f.read_text()
 ns=re.search(r'^namespace (.*)$',s,re.M).group(1)
 for name in re.findall(r'^theorem (\w+)',s,re.M): print('#print axioms '+ns+'.'+name)
