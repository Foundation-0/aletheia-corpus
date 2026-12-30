"""Rebuild derived, unrounded tables and decisions from the sealed raw experiment."""
import csv
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
import verify_audit as audit


if __name__ == '__main__':
    _, summary, numeric, tables, verdict = audit.evaluate()
    for name, rows in zip(audit.TABLES, tables):
        with (root / (name+'.csv')).open('w', newline='') as f:
            writer = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
    for name, data in [('CPU_REPLAY', numeric), ('VERDICTS', verdict), ('NVML', summary)]:
        (root / (name+'.json')).write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
    print(json.dumps(verdict['gates']))
