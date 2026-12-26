"""Losslessly concatenate the three separately guarded measurements."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent / 'dial_compiler_suite'))
from suite_common import need

header = None
trials = []
for mode in ('dual','serial','h2d'):
    record = json.loads((root / f'sm86_pcie_{mode}_probes.json').read_text())
    rows = record.pop('trials')
    need(header is None or record == header, 'inconsistent device or protocol')
    header = record
    need(len(rows) == 267 and all(x['mode'] == mode for x in rows), 'arm missing')
    trials.extend(rows)
(root / 'sm86_pcie_probes.json').write_text(json.dumps(dict(header, trials=trials), separators=(',',':'))+'\n')
