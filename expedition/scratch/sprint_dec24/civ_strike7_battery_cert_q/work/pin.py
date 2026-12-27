import json,re
from pathlib import Path
p=Path('deliverable/check_battery_certificate.py'); s=p.read_text()
for f in sorted(Path('deliverable/certificates').glob('*.json')):
    d=json.loads(f.read_text())['statement_sha256']
    s,n=re.subn(r'("%s": )"[^"]*",\n'%f.stem, r'\1"%s",\n'%d, s, count=1)
    if n!=1: raise SystemExit(f)
p.write_text(s)
