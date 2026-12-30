"""Generate deterministic CSVs and scientific verdicts before the independent replay."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_audit as audit
tables,gates=audit.evaluate()
for name,rows in tables.items():
    Path(name+'.csv').write_text(audit.csv_text(rows))
Path('VERDICTS.json').write_text(json.dumps(gates,indent=2,sort_keys=True)+'\n')
print(gates['gates'])
