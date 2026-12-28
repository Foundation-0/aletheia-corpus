from pathlib import Path
import json
from statistics import median
root=Path('deliverable/results')
for p in sorted(root.glob('*.nvml.json')):
 d=json.loads(p.read_text())
 print(p.name,d['tokens'],d["cleanup_bytes"],d['nvml_peak_mib'],(root/(p.name.split('.')[0]+'.mib')).read_text().strip(),d['success'])
