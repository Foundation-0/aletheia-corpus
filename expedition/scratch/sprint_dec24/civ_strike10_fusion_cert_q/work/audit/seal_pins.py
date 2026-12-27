import sys,json
from pathlib import Path
sys.path.insert(0,'.')
import check_fusion_certificate as c
p=Path('check_fusion_certificate.py')
s=p.read_text()
for k in c.KINDS:
    data=json.loads(Path("certificates",k+".json").read_bytes())
    if c.CONTRACT[k]!=data['statement']: raise ValueError(k)
    s=s.replace(c.PINS[k],c.digest_of(c.CONTRACT[k]))
p.write_text(s)
