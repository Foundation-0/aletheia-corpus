from pathlib import Path
import hashlib
for p in Path('lean_checks').glob('*.txt'):
 if p.name=='toolchain.txt':continue
 h,f=p.read_text().splitlines()[0].split('  ')
 if h!=hashlib.sha256(Path(f).read_bytes()).hexdigest():print('drift',f)
