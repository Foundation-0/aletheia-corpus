import json
from pathlib import Path
p=Path('deliverable/results/spec-lookup.json')
if p.exists():
 report=json.loads(p.read_text())
 print('prompts',list(map(len,report['prompts'])),report.get('snapshot_bytes'),len(report['runs']))
 for r in report['runs'][-10:]:
  print(r['round'],r['prompt'],r['arm'],round(r['tps'],3),round(r['energy_tok_per_j'],4),len(r['cycles']),sum(c[-1] for c in r['cycles']),r['state'][:10])
